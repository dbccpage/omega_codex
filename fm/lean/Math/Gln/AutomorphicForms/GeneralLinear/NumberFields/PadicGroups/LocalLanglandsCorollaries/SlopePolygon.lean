import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.ConvexPolygon

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace PolygonLc
open LanglandsClassification JacquetExponents JacquetInducedEmbedding WeightLc
variable {n m m' k : ℕ} {h : m + m' = n} {τ : Irr v m} {τ' : Irr v m'} {θ θ' : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)} {c : ℂ} {x : ℝ}
variable (v n k) in
def Over (θ : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)) (c : ℂ) : Prop := (∀ y, low θ y ≤ order v c - k * y) ∧ (k = n → order v c = slopeSum θ id)
omit [AdeleTopologyProperties K] in
theorem over_add (h : m + m' = n) {i j c₁ c₂} (a : Over v m i θ c₁) (b : Over v m' j θ' c₂) (hi : i ≤ m) (hj : j ≤ m') (e : order v c = order v c₁ + order v c₂) : Over v n (i + j) (θ + θ') c :=
  ⟨fun y => by rw [low_add, e]; push_cast; linarith [a.1 y, b.1 y], fun z => by rw [mom_add_left₂, e, a.2 (by omega), b.2 (by omega)]⟩
theorem dim (H : Ctx L R a ε par) (g : Graded (par τ) θ) : slopeSum θ 1 = m := by simp [slopeSum_one g, ParameterSlopeDecomposition.param_one (H.built.bijection.parameter τ)]
theorem hull (H : Ctx L R a ε par) (π : Irr v n) (g : Graded (par π) θ) : (∀ k c, π.Exponent L k c → Over v n k θ c) ∧ ∀ y, ∃ k c, π.Exponent L k c ∧ low θ y = order v c - k * y := by
  induction n using Nat.strong_induction_on generalizing θ with | _ n ih => ?_
  have Z y (z : low θ y = 0) : ∃ k c, π.Exponent L k c ∧ low θ y = order v c - k * y := ⟨0, 1, (exponent_zero π).2 rfl, by simp [z, order_one]⟩
  obtain ⟨x, b | ⟨m, m', h, τ, τ', b, b', em⟩⟩ := (s_langlands L).datum n π
  · obtain ⟨θ', s, g'⟩ := (H.built.slopes n π x).1.1 b
    obtain rfl := graded_unique H.set.place g g'
    have e y : low θ y = n * min (x - y) 0 := by rw [low, slopeSum_of_support_subset_singleton s, dim H g]
    refine ⟨fun k c d => ⟨fun y => ?_, fun z => by rw [(b k c d).2 z, slopeSum_of_support_subset_singleton s, dim H g, id]⟩, fun y => (le_total y x).elim (fun l => Z y (by simp [e, l])) fun l =>
      ⟨n, _, (exponent_top π).2 rfl, by rw [e, order_central b, min_eq_left (sub_nonpos.2 l), mul_sub]⟩⟩
    have : (k : ℝ) ≤ n := Nat.cast_le.2 d.1
    nlinarith [e y, (b k c d).1, min_le_left (x - y) 0, min_le_right (x - y) 0, k.cast_nonneg (α := ℝ)]
  · have S := (H.built.slopes m τ x).1.1 b
    have S' := (H.built.slopes m' τ' x).2.1 b'
    obtain ⟨⟨θ₁, s, g₁⟩, θ₂, s', g₂⟩ := And.intro S S'
    obtain rfl := graded_unique H.set.place ((H.built.bijection.langlands h π τ τ' x S S').1 em ▸ g) (graded_add g₁ g₂)
    have A := ih m (by have := τ'.pos; omega) τ g₁
    have B := ih m' (by have := τ.pos; omega) τ' g₂
    refine ⟨fun k c d => ?_, fun y => (le_total y x).elim (fun l => Z y ?_) fun l => ?_⟩
    · obtain ⟨i, j, c₁, c₂, rfl, e, u, u'⟩ := split em d
      exact over_add h (A.1 _ _ u) (B.1 _ _ u') u.1 u'.1 e
    · rw [low_add, low_zero fun z m => l.trans (s m).ge, low_zero fun z m => l.trans (s' m).le, add_zero]
    · obtain ⟨j, c, u, e⟩ := B.2 y
      have u' := (exponent_top (L := L) τ).2 rfl
      refine ⟨_, _, (s_stages L n m m' h π τ τ' em).2 j _ c u' u, ?_⟩
      rw [low_add, e, order_mul (exponent_ne u') (exponent_ne u), order_central b, low, slopeSum_of_support_subset_singleton s, dim H g₁, min_eq_left (sub_nonpos.2 l)]
      push_cast; ring
theorem other {J : Adm v n} {ℓ} (i : J.IsInduced h τ τ' ℓ) (b : τ.Pure L x) (b' : τ'.Above L x) :
    J.ρ.IsIrreducible ∨ ∃ π : Irr v n, J.Subquotient π.toAdm ∧ ∀ c, π.Exponent L m c → order v c ≠ m * x := by
  have A := (s_induced L n m m' h τ τ').2 J ℓ i
  obtain ⟨π, l, z, j⟩ := ex h τ τ' L
  obtain ⟨f, d⟩ := A.frobenius _ l j
  let S := Adm.mapSub f ⊤
  have := nontrivial_tensor τ τ'
  have := A.value.2.nontrivial
  refine (eq_or_ne S ⊤).imp (fun e => isIrreducible_of_surjective π.irr f.toLinearMap (f.isIntertwining _ _) fun y => (Adm.mem_mapSub.1 (sub_eq_top.1 e y)).imp fun _ a => a.2) fun e => ?_
  have := J.nontrivial_quot S e
  obtain ⟨y, hy⟩ := exists_ne (0 : (J.quot S).V)
  obtain ⟨σ, T, u, g, hg⟩ := (s_simple v).quotient n (J.quot S) y π.pos hy
  have Q : (J.quot S).Subquotient σ.toAdm := ⟨T, g, σ.surjective (f := g.toLinearMap) (g.isIntertwining _ _) (DFunLike.ne_iff.2 ⟨_, hg⟩)⟩
  refine ⟨σ, (J.subquotient_quot S).trans Q, fun c u o => ?_⟩
  obtain ⟨r, z', w⟩ := ((s_exponents L).functional n _ m c u.1).1 ((s_exponents L).subquotient n _ _ m c Q u)
  refine z' (LinearMap.ext ((J.proj_surjective S).forall.2 fun y => ?_))
  obtain ⟨y', e'⟩ := j.surjective z (ℓ y)
  have := top (l := r ∘ₗ S.toSubmodule.mkQ) A.value.1 (faithful i (.id _) Function.injective_id) b b' ⟨w.1, fun y => w.2 (J.proj S y)⟩ o (y - f y') (by rw [map_sub, d, e', sub_self])
  rw [map_sub, sub_eq_zero] at this
  exact this.trans ((congrArg r ((J.proj_eq_zero S).2 ⟨y', trivial, rfl⟩)).trans (map_zero r))
end PolygonLc
open PolygonLc LanglandsClassification JacquetExponents WeightLc

theorem c_polygon (H : Ctx L R a ε par) (J : St_induce v) : St_polygon par := by
  intro n m m' h τ τ' I ℓ x i S S'
  have b := (H.built.slopes m τ x).1.2 S
  refine (other i b ((H.built.slopes m' τ' x).2.2 S')).imp_right fun ⟨π, Q, N⟩ => ⟨π, Q, fun θ θ' g g' => ?_⟩
  obtain ⟨⟨θ₁, s, g₁⟩, θ₂, s', g₂⟩ := And.intro S S'
  obtain rfl := graded_unique H.set.place g' (graded_add g₁ g₂)
  obtain ⟨⟨A, B⟩, C⟩ := And.intro (And.intro (hull H τ g₁).1 (hull H τ' g₂).1) (hull H π g)
  have G k c (u : π.Exponent L k c) : ∃ i j c₁ c₂, i + j = k ∧ order v c = order v c₁ + order v c₂ ∧ τ.Exponent L i c₁ ∧ τ'.Exponent L j c₂ := by
    obtain ⟨hk, e, y, d⟩ := (s_exponents L).subquotient n _ _ k c Q u
    obtain ⟨i, j, c₁, c₂, r, rfl, w, w', -⟩ := s_geometric L n m m' h I τ τ' ℓ k c e y i hk d
    exact ⟨i, j, c₁, c₂, r, order_mul (exponent_ne w) (exponent_ne w'), w, w'⟩
  have O k c (u : π.Exponent L k c) : Over v n k (θ₁ + θ₂) c := by
    obtain ⟨i, j, c₁, c₂, rfl, e, w, w'⟩ := G k c u
    exact over_add h (A _ _ w) (B _ _ w') w.1 w'.1 e
  obtain ⟨y', l, l'⟩ := exists_gap s'
  obtain ⟨y, r, r'⟩ := exists_between l
  have u := (exponent_top (L := L) π).2 rfl
  refine spread_lt (y := y) (by rw [mom_add_left₂, dim H g, dim H g₁, dim H g₂, ← h, Nat.cast_add]) (((C.1 _ _ u).2 rfl).symm.trans ((O _ _ u).2 rfl))
    (fun y => have ⟨k, c, w, e⟩ := C.2 y; e ▸ (O k c w).1 y) ?_
  obtain ⟨k, c, u, e⟩ := C.2 y
  obtain ⟨i, j, c₁, c₂, rfl, e', w, w'⟩ := G k c u
  have o := (B _ _ w').1 y'
  have o' := (b _ _ w).1
  rw [low_zero l'] at o
  rw [e, e', low_add, low_zero (θ := θ₂) fun z m => r'.le.trans (l' z m), low, slopeSum_of_support_subset_singleton s, dim H g₁, min_eq_left (sub_nonpos.2 r.le)]
  push_cast
  rcases j.eq_zero_or_pos with rfl | z
  · rcases (show i ≤ m from w.1).eq_or_lt with rfl | z
    · exact absurd (by rw [e', (b _ _ w).2 rfl, (exponent_zero τ').1 w', order_one, add_zero]) (N c u)
    · nlinarith [mul_pos (sub_pos.2 (Nat.cast_lt (α := ℝ).2 z)) (sub_pos.2 r), Nat.cast_zero (R := ℝ)]
  · nlinarith [mul_nonneg (sub_nonneg.2 (Nat.cast_le (α := ℝ).2 w.1)) (sub_pos.2 r).le, mul_pos (Nat.cast_pos (α := ℝ).2 z) (sub_pos.2 r')]

end GeneralLinearForms.LocalBijection
