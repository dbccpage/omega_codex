import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parameters.ReciprocityStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Recip
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {j : PadicAlgCl ℓ ≃+* ℂ}

theorem free : Free := ⟨fun K _ _ ℓ _ => by
  obtain ⟨E, C, R, Z, -⟩ := (GeneralLinearForms.Reciprocity.galoisSide K).2 ℓ
  refine ⟨E.family, E.finite, C.twist, C.subquotient, C.semisimple, fun s n u a => ?_, C.tensor, C.dual, R, fun j d r r' β s s' m m' => ?_,
    fun j d r a => (Z j d r a).1, fun j d r w a h => (Z j d r h).2 w a⟩
  · obtain ⟨r, x, y, z, -⟩ := GeneralLinearForms.Reciprocity.s_sum K ℓ s n u
    exact ⟨r, y a, x, z⟩
  · refine (GeneralLinearForms.Reciprocity.brauer_nesbitt₂ _ _ d r.1).1 r'.1 s s' fun σ => ?_
    simpa using (GeneralLinearForms.Reciprocity.s_tr K j).sum d 1 r (fun _ => d) (fun _ => r') (fun _ => β) (by rw [Fin.sum_univ_one]; exact m) (fun _ => m') σ⟩

theorem rank_shifted (P : Isobaric K) (x : ℝ) : rank (shifted P x) = P.rank := by simp [rank, shifted, Isobaric.rank]

theorem roots_shifted (P : Isobaric K) (w : ℤ) : (shifted P (-(w : ℝ) / 2)).roots = weighted w P.roots := funext fun v => by
  have e : ((q v ^ (-(-(w : ℝ) / 2)) : ℝ) : ℂ) = (√(q v) : ℂ) ^ w := by
    rw [Real.sqrt_eq_rpow, ← Complex.ofReal_zpow, ← Real.rpow_intCast, ← Real.rpow_mul (GeneralLinearForms.Reciprocity.q_pos v).le]
    congr 2; ring
  simp only [Shifted.roots, shifted, weighted, Isobaric.roots, Multiset.bind_map, Multiset.map_bind, e, mul_comm]

section
variable (k : GoodField₂.GoodFieldProperties K)
include k

theorem card_roots (P : Shifted K) : ∀ᶠ v in cofinite, (P.roots v).card = rank P :=
  (sat k.level k.shift P).mono fun _ e => (GeneralLinearForms.Reciprocity.card_sat e).trans (k.shift.size P).2

theorem dimension (d : ℕ) (r : Adic K ℓ d) (P : Shifted K) (m : Matches j r P) : rank P = d :=
  ((GeneralLinearForms.Reciprocity.s_tr K j).card d _ r _ m (card_roots k P)).symm

theorem back {Y : RealIsobaricSum K} {β} (h : GeneralLinearForms.Reciprocity.IsLAlgebraicWith Y β) : ∃ P : Shifted K, IsLAlgebraic₂ P ∧ rank P = Y.rank ∧ P.roots =ᶠ[cofinite] β := by
  obtain ⟨P, l, e⟩ := exists_shifted_isLAlgebraic k.shift h
  have : Infinite (Pl K) := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨v, x, y, z⟩ := ((card_roots k P).and (h.1.and e)).exists
  exact ⟨P, l, by rw [← x, ← z, GeneralLinearForms.Reciprocity.card_sat y], e.symm⟩

theorem inf (P : Isobaric K) (τ l) : P.toIsobaricSumUnshifted.HasIsobaricInfinitesimalCharacter τ l ↔ l = P.exponents τ := by
  rw [Isobaric.toIsobaricSumUnshifted, k.shift.inf]
  simp [Isobaric.exponents, Multiset.bind_map]

theorem algebraic (α : Pl K → Multiset ℂ) (d a : ℕ) : IsAlgebraic α d a ↔ GeneralLinearForms.Reciprocity.Algebraic α d a := by
  constructor
  · rintro ⟨P, rfl, w, e⟩
    have h := (k.sum.has P).1
    exact ⟨P.toIsobaricSumUnshifted, h.1, (k.sum.max P _ _ h .rfl).2.1, (h.2.and e).mono fun v h => h.2 ▸ h.1, fun τ => ⟨_, (inf k P τ _).2 rfl, w τ⟩⟩
  · rintro ⟨Y, u, rfl, s, w⟩
    obtain ⟨Q, z, -, -, s', i⟩ := k.shift.ex Y (s.mono fun _ e => ⟨_, e⟩)
    obtain ⟨P, rfl⟩ : ∃ P : Isobaric K, Q = P.map fun π => (π, (0 : ℝ)) :=
      ⟨Q.map Prod.fst, by rw [Multiset.map_map]; exact (Multiset.map_id Q).symm.trans (Multiset.map_congr rfl fun y hy => Prod.ext rfl (z u y hy))⟩
    have e : P.roots =ᶠ[cofinite] α := s.mono fun v h => ((k.sum.sat P v _).1 (s' v _ h)).2
    refine ⟨P, (k.sum.max P Y α ⟨u, s⟩ e).2.1.symm, fun τ => ?_, e⟩
    obtain ⟨l, x, y⟩ := w τ
    exact (inf k P τ l).1 (i τ l x) ▸ y

theorem classes (R : MainStatements₂.Reciprocity K j) {d : ℕ} {A : Shifted K → Prop} {B : Adic K ℓ d → Prop} (s : ∀ r, B r → Semisimple fun σ => (r σ).val)
    (e : ∀ (r : Adic K ℓ d) P, Semisimple (fun σ => (r σ).val) → IsLAlgebraic₂ P → Matches j r P → (B r ↔ A P)) : Classes j A B := by
  have iso (r r' : Adic K ℓ d) (P) (m : Matches j r P) (b : Isomorphic r r') : Matches j r' P := m.mono fun v => (GeneralLinearForms.Reciprocity.s_tr K j).iso _ r r' _ _ b
  have eqv := GeneralLinearForms.Reciprocity.Isomorphic.equivalence (G := GaloisGroup K) (k := PadicAlgCl ℓ) (d := d)
  obtain ⟨E, h⟩ := GeneralLinearForms.Reciprocity.exists_equiv (X := {P : Shifted K // IsLAlgebraic₂ P ∧ rank P = d ∧ A P}) (Y := {r : Adic K ℓ d // Arithmetic r ∧ B r}) (a := Eq)
    (b := fun r r' => Isomorphic r.1 r'.1) eq_equivalence ⟨fun _ => eqv.1 _, eqv.2, eqv.3⟩ (fun x r => Matches j r.1 x.1)
    (fun ⟨P, l, n, p⟩ => by
      obtain ⟨d', r, a, s, m⟩ := R.toGalois P l
      obtain rfl := n.symm.trans (dimension k _ r P m)
      exact ⟨⟨r, a, (e r P s l m).2 p⟩, m⟩)
    (fun ⟨r, a, b⟩ => by
      obtain ⟨P, ⟨l, m⟩, -⟩ := R.toAutomorphic d r a
      exact ⟨⟨P, l, dimension k _ r P m, (e r P (s r b) l m).1 b⟩, m⟩)
    (fun x x' r r' m m' => ⟨fun a => R.unique d _ _ _ (s _ r.2.2) (s _ r'.2.2) (a ▸ m) m',
      fun b => Subtype.ext ((R.toAutomorphic d _ r'.2.1).unique ⟨x.2.1, iso _ _ _ m b⟩ ⟨x'.2.1, m'⟩)⟩)
    fun x r r' m b => iso _ _ _ m b
  exact ⟨Equiv.trans ⟨Quot.mk _, Quot.lift id fun _ _ => id, fun _ => rfl, Quot.ind fun _ => rfl⟩ E, h⟩

theorem poles (W : Link.CompletedRiemannHypothesisSystems K) (P : Isobaric K) (n : ℕ) (h : HasPole P.roots n) (u : ℝ) : P.isobaricPoleOrder u = if u = 0 then n else 0 := by
  obtain ⟨a, b, c⟩ := k.sum.has P
  obtain ⟨T, w⟩ := W _ _ b c
  rw [← k.sum.pole P _ _ T .rfl w u, (GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂.s_pole K).whole _ n _ T h (.of_eq (k.sum.max P _ _ a .rfl).2.2.1) w, Multiset.count_replicate]
  simp [eq_comm]
end

theorem HasPole.congr {a b : Pl K → Multiset ℂ} {n : ℕ} (h : HasPole a n) (e : a =ᶠ[cofinite] b) : HasPole b n :=
  ⟨(h.1.and e).mono fun _ h => h.2 ▸ h.1, fun c x => h.2 c (x.trans e.symm)⟩

theorem form [Footing] (g : Good K) (j : PadicAlgCl ℓ ≃+* ℂ) (d : ℕ) (r : Adic K ℓ d) (w a) (ar : Arithmetic r) (p : PureOf j r w a) : ∃! P, IsFormOf w a P := by
  have k := GoodField₂.formProperties_of_good g
  have F := goodOf.fields K g
  have W := (Footing.fields.1.2.2.2.2 K g).1.riemann.2.1
  have : Infinite (Pl K) := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
  have one (π : CuspidalRep K) : ∀ᶠ v in cofinite, ∀ z ∈ π.roots v, ‖z‖ = 1 := (k.level.invariants π).unramified.mono fun v u => (F.ramanujan.1 π).unramified v u.1
  obtain ⟨Q, ⟨L, M⟩, -⟩ := ((F.reciprocity ℓ).2 j).toAutomorphic d r ar
  have e : Q.roots =ᶠ[cofinite] weighted w a := (GeneralLinearForms.Reciprocity.s_tr K j).inj _ r _ _ M p.2
  have hx (y) (hy : y ∈ Q) : y.2 = -(w : ℝ) / 2 := by
    obtain ⟨v, e, u, o, c⟩ := (e.and (p.1.and ((one y.1).and (card_roots k {y})))).exists
    obtain ⟨z, mz⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < (y.1.roots v).card by
      have := y.1.pos
      simp [Shifted.roots, rank] at c; omega)
    have h := GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂.Weighted.norm_weighted (w := w) u (z * (q v ^ (-y.2) : ℝ))
      ((show Q.roots v = GeneralLinearForms.Reciprocity.weighted w a v from e) ▸ Multiset.mem_bind.2 ⟨y, hy, Multiset.mem_map_of_mem _ mz⟩)
    have q0 := (GeneralLinearForms.Reciprocity.q_pos v)
    rw [norm_mul, o z mz, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg q0.le _), Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul q0.le,
      Real.rpow_right_inj q0 (by linarith [(Main.Top.numberFieldPlaces_residueCard_holds K).1 v])] at h
    linarith
  obtain ⟨P, rfl⟩ : ∃ P : Isobaric K, Q = shifted P (-(w : ℝ) / 2) :=
    ⟨Q.map Prod.fst, by rw [shifted, Multiset.map_map]; exact (Multiset.map_id Q).symm.trans (Multiset.map_congr rfl fun y hy => Prod.ext rfl (hx y hy))⟩
  have ea : P.roots =ᶠ[cofinite] a := e.mono fun v h => GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂.Weighted.weighted_inj (w := w) ((congrFun (roots_shifted P w) v).symm.trans h)
  obtain ⟨n, hn, -⟩ := (free.galois K ℓ).zeros j d r w a ar p
  have po := poles k W P n (hn.congr ea.symm)
  refine ⟨P, ⟨ea, L, by simpa [po] using hn, fun S s => ?_, fun ℓ' _ j' => ?_⟩, fun P' h => F.foundations.unique _ _ (h.roots.trans ea.symm)⟩
  · obtain ⟨μ, T, Λ, c, -⟩ := F.riemann.completion S
    obtain rfl : T = Multiset.replicate (S.isobaricPoleOrder 0) 0 := Multiset.ext.2 fun u => by
      rw [c.poles, Multiset.count_replicate]
      split_ifs with h
      · rw [h]
      · exact Nat.le_zero.1 ((Multiset.countP_le_of_le _ s).trans_eq ((po u).trans (ite_eq_right (Ne.symm h))))
    exact ⟨μ, Λ, c⟩
  · have R := (F.reciprocity ℓ').2 j'
    have (π : CuspidalRep K) : ∃ u : Adic K ℓ' π.n, π ∈ P → Simple (fun σ => (u σ).val) ∧ Arithmetic u ∧ PureOf j' u w π.roots ∧ Isobaric.isobaricPoleOrder {π} 0 = tateRank u w := by
      by_cases h : π ∈ P
      · have l : IsLAlgebraic₂ (shifted {π} (-(w : ℝ) / 2)) := fun y hy => L y (Multiset.mem_of_le (Multiset.map_le_map (Multiset.singleton_le.2 h)) hy)
        obtain ⟨d', u, x, s, m⟩ := R.toGalois _ l
        obtain rfl : π.n = d' := by simpa [rank_shifted, Isobaric.rank] using dimension k _ u _ m
        have o : Isobaric.roots {π} = π.roots := funext fun v => Multiset.singleton_bind ..
        have pu : PureOf j' u w π.roots := ⟨one π, by rw [← o, ← roots_shifted]; exact m⟩
        obtain ⟨n, hn, -, en⟩ := (free.galois K ℓ').zeros j' _ u w _ x pu
        exact ⟨u, fun _ => ⟨(R.irreducible _ u _ l m).2 rfl, x, pu, (poles k W {π} n (o ▸ hn) 0).trans ((ite_eq_left rfl).trans (en (.inl s)))⟩⟩
      · exact ⟨1, fun h' => (h h').elim⟩
    choose u hu using this
    refine ⟨u, hu, fun d' r' p' => ?_⟩
    have m : Matches j' r' (shifted P (-(w : ℝ) / 2)) := GeneralLinearForms.Reciprocity.Matches.congr p'.2 e.symm
    refine ⟨m, (dimension k _ _ _ m).symm.trans (rank_shifted ..), by simpa [shifted] using R.irreducible _ r' _ L m, fun σ => ?_⟩
    obtain ⟨l, rfl⟩ := Quot.exists_rep P
    have := (GeneralLinearForms.Reciprocity.s_tr K j').sum d' l.length r' (fun i => l[i.1].n) (fun i => u l[i.1]) (fun i => weighted w l[i.1].roots) ?_
      (fun i => (hu _ (List.getElem_mem _)).2.2.1.2) σ
    · rw [this, Fin.sum_univ_fun_getElem l fun π => (u π σ).val.trace]
      simp
    · refine GeneralLinearForms.Reciprocity.Matches.congr m (.of_eq ((roots_shifted _ w).trans (funext fun v => ?_)))
      rw [Finset.sum_apply, Fin.sum_univ_fun_getElem l fun π => weighted w π.roots v]
      refine (Multiset.map_bind ..).trans ?_
      simp [Multiset.bind, Multiset.join, weighted]

theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K := by
  have k := GoodField₂.formProperties_of_good g
  have F := goodOf.fields K g
  obtain ⟨G, M⟩ := Footing.fields.1.2.2.2.2 K g
  obtain ⟨W, B⟩ := M.reciprocity
  have onto {d β} : (∃ Y : RealIsobaricSum K, GeneralLinearForms.Reciprocity.IsLAlgebraicWith Y β ∧ Y.rank = d) → ∃ P : Shifted K, IsLAlgebraic₂ P ∧ rank P = d ∧ P.roots =ᶠ[cofinite] β :=
    fun ⟨_, l, n⟩ => n ▸ back k l
  have single (π : CuspidalRep K) (τ) : Isobaric.exponents {π} τ = π.exponents τ := Multiset.singleton_bind ..
  refine ⟨⟨fun π x => ⟨fun l => ?_, ?_⟩, fun α d a => (algebraic k α d a).trans (W.compatible α d a), fun α d a ℓ _ => (algebraic k α d a).trans (W.onePrime α d a ℓ),
      fun P a σ h => ?_, fun α d a ℓ _ x y => ?_, fun y l => ?_, k.shift.unique⟩, fun ℓ _ j => ?_, fun ℓ _ d β p h => ?_⟩
  · obtain ⟨a, m, h, e⟩ := Fields.SingleFieldReciprocity.weightAt G π.form x fun τ => ⟨_, k.form.inf π τ, l _ (Multiset.mem_singleton_self _) τ⟩
    refine ⟨a, m, fun τ => ?_, e⟩
    obtain ⟨l, i, o⟩ := h τ
    rw [single, ← Shift.exponents k.form i]; exact o
  · rintro ⟨a, m, h, e⟩ y hy τ z hz
    obtain rfl := Multiset.mem_singleton.1 hy
    obtain ⟨b, -, rfl⟩ := h τ z (single π τ ▸ hz)
    refine ⟨b - a - m, ?_⟩
    obtain rfl : x = -(m + a / 2) := by linarith
    push_cast; ring
  · obtain ⟨α, x, e⟩ := W.conjugates _ _ a σ ((algebraic k _ _ a).1 ⟨P, rfl, h, .rfl⟩)
    obtain ⟨Q, n, w, e'⟩ := (algebraic k _ _ a).2 x
    refine ⟨Q, n, w, ?_⟩
    filter_upwards [e, e'] with v e e'
    rw [polynomial, e']; exact e
  · obtain ⟨P, n, w, e⟩ := (algebraic k α d a).2 ((W.onePrime α d a ℓ).2 ⟨x, y⟩)
    obtain ⟨μ, T, Λ, c, -⟩ := F.riemann.completion P
    exact ⟨P, n, w, e, μ, T, Λ, c⟩
  · obtain ⟨⟨j⟩, B⟩ := B 2
    exact (B j).pure _ _ (isLAlgebraic_isob_roots k.level k.shift l) (k.shift.size _).1
  · have R := (F.reciprocity ℓ).2 j
    have B := (B ℓ).2 j
    refine ⟨fun d => classes k R (fun r i => GeneralLinearForms.Reciprocity.Irreducible.semisimple (r := r) i) fun r P _ => R.irreducible d r P,
      fun d => classes k R (fun _ s => s) fun _ _ s _ _ => ⟨fun _ => trivial, fun _ => s⟩, dimension k, fun m d V i => ?_,
      fun d r β p h ρ => onto (B.ontoRational d r β p h ρ), form g j⟩
    obtain ⟨Y, β, l, n, h⟩ := B.integral m d V i
    obtain ⟨P, l', n', e⟩ := onto ⟨Y, l, n⟩
    have h' : ∀ᶠ v in cofinite, ∃ f, HasPolynomial V v f ∧ f.map (j.toRingHom.comp (algebraMap ℚ_[ℓ] _)) = monic (P.roots v) := by
      filter_upwards [h, e] with v h e
      exact e ▸ h
    refine ⟨P, ⟨l', n', h'⟩, fun Q ⟨_, _, x⟩ => k.shift.unique _ _ ?_⟩
    filter_upwards [h', x] with v ⟨f, a, b⟩ ⟨f', a', b'⟩
    obtain ⟨σ, c⟩ := charpoly V v
    obtain rfl := (c f a).symm.trans (c f' a')
    exact GeneralLinearForms.Reciprocity.pol_inj (b'.symm.trans b)
  · obtain ⟨⟨j⟩, B⟩ := B ℓ
    exact onto ((B j).ontoPure d β p h)

end GeneralLinearForms.MainStatements₂.Recip
