import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.AlgebraicToUnitary

open NumberField Filter RamanujanSelberg Polynomial
noncomputable section
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements (OfWeight pol)
open FiniteCoverTheory.Statement (HasPolynomial polynomial)
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {j : PadicAlgCl ℓ ≃+* ℂ} {d : ℕ}

theorem Matches.congr {r : Rep K (PadicAlgCl ℓ) d} {β β' : Sys K} (h : Matches j r β) (e : β =ᶠ[cofinite] β') : Matches j r β' :=
  (Eventually.and h e).mono fun _ h => h.2 ▸ h.1
theorem IsLAlgebraicWith.congr {Y : RealIsobaricSum K} {β β' : Sys K} (h : IsLAlgebraicWith Y β) (e : β =ᶠ[cofinite] β') : IsLAlgebraicWith Y β' :=
  ⟨(h.1.and e).mono fun _ h => h.2 ▸ h.1, h.2⟩
theorem card_sat {Y : RealIsobaricSum K} {v a} (h : Y.HasIsobaricSatakeParameters v a) : a.card = Y.rank := by
  obtain ⟨b, h, rfl⟩ := h
  simp [RealIsobaricSum.rank, Multiset.card_sum, (h _).1]
theorem shift_shift (m : ℤ) (β : Sys K) : shift (-m) (shift m β) = β := funext fun v => by
  have : (q v : ℂ) ^ m ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (q_pos v).ne')
  simp [shift, Multiset.map_map, this]
theorem pol_sum {s : ℕ} (b : Fin s → Multiset ℂ) : pol (∑ i, b i) = ∏ i, pol (b i) := by
  induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction <;> simp_all [pol]
theorem pol_inj {a b : Multiset ℂ} (h : pol a = pol b) : a = b := by
  simpa [pol, roots_multiset_prod_X_sub_C] using congrArg roots h
theorem Irreducible.semisimple {G k : Type} [Field k] {r : G → GL (Fin d) k} (h : Irreducible r) : Semisimple r := fun V s =>
  (h.2 V s).elim (fun e => ⟨⊤, fun _ _ _ => trivial, e ▸ isCompl_bot_top⟩) fun e => ⟨⊥, by simp [Stable], e ▸ isCompl_top_bot⟩
theorem Isomorphic.equivalence {G k : Type} [Field k] : Equivalence (Isomorphic (G := G) (k := k) (d := d)) :=
  ⟨fun _ => ⟨1, by simp⟩, fun ⟨A, h⟩ => ⟨A⁻¹, fun g => by rw [h]; group⟩, fun ⟨A, h⟩ ⟨B, h'⟩ => ⟨B * A, fun g => by rw [h', h]; group⟩⟩

theorem exists_equiv {X Y : Type} {a : X → X → Prop} {b : Y → Y → Prop} (ha : Equivalence a) (hb : Equivalence b) (M : X → Y → Prop) (l : ∀ x, ∃ y, M x y) (r : ∀ y, ∃ x, M x y)
    (e : ∀ x x' y y', M x y → M x' y' → (a x x' ↔ b y y')) (c : ∀ x y y', M x y → b y y' → M x y') :
    ∃ E : Quot a ≃ Quot b, ∀ x y, E (Quot.mk _ x) = Quot.mk _ y ↔ M x y := by
  choose f hf using l
  choose g hg using r
  refine ⟨⟨Quot.map f fun x x' h => (e _ _ _ _ (hf x) (hf x')).1 h, Quot.map g fun y y' h => (e _ _ _ _ (hg y) (hg y')).2 h,
    Quot.ind fun x => Quot.sound ((e _ _ _ _ (hg _) (hf x)).2 (hb.1 _)), Quot.ind fun y => Quot.sound ((e _ _ _ _ (hf _) (hg y)).1 (ha.1 _))⟩, fun x y => ?_⟩
  exact ⟨fun h => c _ _ _ (hf x) (hb.eqvGen_iff.1 (Quot.eqvGen_exact h)), fun h => Quot.sound ((e _ _ _ _ (hf x) h).1 (ha.1 _))⟩

variable (K j) in
structure Steps : Prop where
  bn : BrauerNesbittTheorem₃
  members : St_members K
  par : St_par K
  join : St_join K
  tr : St_tr K j
  sum : St_sum K ℓ
  tate : St_tate K ℓ
  adic : St_adic K ℓ
  mot : MotiveGivesIrreducibleRep K j
  back : St_back K j

namespace Steps
variable (t : AdelicTransferComparison.Transfers) (h : Steps K j)
include h

theorem trace_eq {d' : ℕ} {r : Rep K (PadicAlgCl ℓ) d} {r' : Rep K (PadicAlgCl ℓ) d'} {β} (m : Matches j r β) (m' : Matches j r' β) (σ) : (r σ).val.trace = (r' σ).val.trace := by
  simpa using h.tr.sum d 1 r (fun _ => d') (fun _ => r') (fun _ => β) (by simpa using m) (fun _ => m') σ

theorem unique (r r' : Rep K (PadicAlgCl ℓ) d) (β) (s : Semisimple r) (s' : Semisimple r') (m : Matches j r β) (m' : Matches j r' β) : Isomorphic r r' :=
  (h.bn _ _ d r.1).1 r'.1 s s' (h.trace_eq m m')

theorem onto (r : Rep K (PadicAlgCl ℓ) d) (a : Arithmetic r) : ∃ Y β, IsLAlgebraicWith Y β ∧ Y.rank = d ∧ Matches j r β := by
  obtain ⟨_, tw, -, T⟩ := h.tate
  obtain ⟨m, i⟩ := (T d r).1 a
  obtain ⟨s, α, n, a, alg, M⟩ := h.back d _ i
  obtain ⟨Y, hY⟩ := h.join s α n a (-m) alg
  have := (((T d _).2 (-m)).2.2.2.2.2 j).1 _ M
  rw [((T d r).2 m).2.1] at this
  exact ⟨Y, _, hY, (h.tr.card _ _ _ _ this (hY.1.mono fun _ => card_sat)).symm, this⟩

include t
theorem pieces {Y : RealIsobaricSum K} {β} (l : IsLAlgebraicWith Y β) : ∃ (u : ∀ i, Rep K (PadicAlgCl ℓ) (Y.f i).n) (b : Fin Y.r → Sys K),
    (∀ i, Irreducible (u i) ∧ Arithmetic (u i) ∧ Matches j (u i) (b i)) ∧ β =ᶠ[cofinite] ∑ i, b i := by
  obtain ⟨_, tw, -, T⟩ := h.tate
  obtain ⟨α, a, m, H, e⟩ := s_split t K Y β l
  have (i : Fin Y.r) : ∃ u : Rep K (PadicAlgCl ℓ) (Y.f i).n, Irreducible u ∧ Arithmetic u ∧ Matches j u (shift (m i) (scale (a i) (α i))) := by
    obtain ⟨d, r, irr, ⟨un, int⟩, M⟩ := h.mot _ _ ((h.par _ _ _ (H i).1 (H i).2.1).2 ℓ _)
    obtain rfl := h.tr.card d (Y.f i).n r _ M ((H i).1.mono fun v s => by simpa [scale] using s.1)
    obtain ⟨-, -, a, -, b, c⟩ := (T _ r).2 (m i)
    exact ⟨_, a irr, b ⟨un, 0, int⟩, (c j).1 _ M⟩
  choose u hu using this
  exact ⟨u, _, hu, e⟩

theorem attached {Y : RealIsobaricSum K} {β} (l : IsLAlgebraicWith Y β) : ∃ r : Rep K (PadicAlgCl ℓ) Y.rank, Semisimple r ∧ Arithmetic r ∧ Matches j r β := by
  obtain ⟨u, b, hu, e⟩ := h.pieces t l
  obtain ⟨r, s, a, -, p⟩ := h.sum _ _ u
  refine ⟨r, s fun i => (hu i).1.semisimple, a fun i => (hu i).2.1, Matches.congr ?_ e.symm⟩
  refine (eventually_all.2 fun i => (hu i).2.2).mono fun v H => ?_
  rw [Finset.sum_apply, pol_sum, Polynomial.map_prod]
  exact p v _ H

theorem irreducible (r : Rep K (PadicAlgCl ℓ) d) (Y β) (l : IsLAlgebraicWith Y β) (m : Matches j r β) : Irreducible r ↔ Y.r = 1 := by
  obtain ⟨u, b, hu, e⟩ := h.pieces t l
  have tr := h.tr.sum d _ r _ u b (m.congr e) fun i => (hu i).2.2
  refine ⟨fun i => (h.bn _ _ d r.1).2.2 _ _ (fun i => (u i).1) i (fun i => (Y.f i).pos) tr, fun o => ?_⟩
  obtain ⟨_, f, x⟩ := Y
  subst o
  exact (h.bn _ _ _ (u 0).1).2.1 d r.1 (hu 0).1 fun σ => ((tr σ).trans (Fin.sum_univ_one _)).symm

theorem classes {P : RealIsobaricSum K → Prop} {Q : Rep K (PadicAlgCl ℓ) d → Prop} (s : ∀ r, Q r → Semisimple r)
    (e : ∀ (r : Rep K (PadicAlgCl ℓ) d) Y β, Semisimple r → IsLAlgebraicWith Y β → Matches j r β → (Q r ↔ P Y)) : Classes j P Q := by
  refine exists_equiv (X := Sums K d P) (Y := {r : Rep K (PadicAlgCl ℓ) d // Arithmetic r ∧ Q r}) (a := fun x y => x.1.2 =ᶠ[cofinite] y.1.2) (b := fun r r' => Isomorphic r.1 r'.1)
    ⟨fun _ => .rfl, .symm, .trans⟩ ⟨fun _ => Isomorphic.equivalence.1 _, Isomorphic.equivalence.2, Isomorphic.equivalence.3⟩
    (fun x r => Matches j r.1 x.1.2) ?_ ?_ (fun x x' r r' m m' => ⟨fun a => ?_, fun b => ?_⟩) fun x r r' m b => m.mono fun v => h.tr.iso _ r.1 r'.1 _ _ b
  · rintro ⟨⟨Y, β⟩, l, rfl, p⟩
    obtain ⟨r, s, a, m⟩ := h.attached t l
    exact ⟨⟨r, a, (e r Y β s l m).2 p⟩, m⟩
  · rintro ⟨r, a, q⟩
    obtain ⟨Y, β, l, n, m⟩ := h.onto r a
    exact ⟨⟨(Y, β), l, n, (e r Y β (s r q) l m).1 q⟩, m⟩
  · exact h.unique _ _ _ (s _ r.2.2) (s _ r'.2.2) (m.congr a) m'
  · exact h.tr.inj _ r'.1 _ _ (m.mono fun v => h.tr.iso _ _ _ _ _ b) m'

omit h in
theorem one {Y : RealIsobaricSum K} {β} (l : IsLAlgebraicWith Y β) (o : Y.r = 1) : ∃ (f : Form K) (α : Sys K) (a : ℕ) (m : ℤ), f.n = Y.rank ∧ (∀ᶠ v in cofinite, Sat v f.φ (α v)) ∧
    Algebraic α f.n a ∧ β =ᶠ[cofinite] shift m (scale a α) := by
  obtain ⟨α, a, m, H, e⟩ := s_split t K Y β l
  obtain ⟨_, f, x⟩ := Y
  subst o
  exact ⟨f 0, α 0, a 0, m 0, by simp [RealIsobaricSum.rank], (H 0).1, algebraic_one _ (H 0).1 (H 0).2.1, e.trans (.of_eq (Fin.sum_univ_one _))⟩

theorem ontoPure (d : ℕ) (β : Sys K) : IsPureWeilSystem β → (∀ j' : PadicAlgCl ℓ ≃+* ℂ, ∃ r : Rep K (PadicAlgCl ℓ) d, Matches j' r β) → ∃ Y, IsLAlgebraicWith Y β ∧ Y.rank = d := by
  rintro ⟨α, a, m, w, e⟩ H
  obtain ⟨_, tw, -, T⟩ := h.tate
  have e : shift m β =ᶠ[cofinite] scale a α := e.mono fun v e => (pol_inj ((polynomial_eq ..).symm.trans e)).symm
  have alg := ((weak t K).onePrime α d a ℓ).2 ⟨w, h.adic d a α w fun j' => (H j').elim fun r M => ⟨_, ((((T d r).2 m).2.2.2.2.2 j').1 _ M).congr e⟩⟩
  obtain ⟨Y, l⟩ := h.join 1 (fun _ => α) (fun _ => d) (fun _ => a) (-m) fun _ => alg
  have l : IsLAlgebraicWith Y β := l.congr (e.mono fun v e => by
    rw [Fin.sum_univ_one, ← shift_shift m β]; exact congrArg (Multiset.map _) e.symm)
  obtain ⟨r, M⟩ := H j
  exact ⟨Y, l, (h.tr.card _ _ _ _ M (l.1.mono fun _ => card_sat)).symm⟩

theorem bijection : Bijection K j where
  cuspidal d := h.classes t (fun _ i => i.semisimple) fun r Y β _ => h.irreducible t r Y β
  isobaric d := h.classes t (fun _ s => s) fun _ _ _ s _ _ => ⟨fun _ => trivial, fun _ => s⟩
  members := h.members
  unique _ := h.unique
  irreducible _ := h.irreducible t
  onto _ := h.onto
  integral m d V i := by
    obtain ⟨r, a, H⟩ := h.tr.base m d V i
    obtain ⟨Y, β, l, n, M⟩ := h.onto r a
    exact ⟨Y, β, l, n, H β M⟩
  pure Y β l o := by
    obtain ⟨f, α, a, m, -, -, alg, e⟩ := one t l o
    refine ⟨α, a, -m, (((weak t K).compatible _ _ _).1 alg).1, e.mono fun v e => ?_⟩
    rw [polynomial_eq, e]
    exact congrArg pol (congrFun (shift_shift m _) v).symm
  ontoPure := h.ontoPure t
  ontoRational d r β p M ρ := h.ontoPure t d β p fun j' => ⟨r, (Eventually.and M ρ).mono fun v ⟨M, P, e⟩ => by
    rw [← e, Polynomial.map_map] at M ⊢
    rwa [RingHom.ext_rat ((j'.symm : ℂ →+* PadicAlgCl ℓ).comp _) ((j.symm : ℂ →+* PadicAlgCl ℓ).comp (algebraMap ℚ ℂ))]⟩
  riemann d r a i := by
    obtain ⟨Y, β, l, rfl, M⟩ := h.onto r a
    have A := (MainTheorems₃.partial_all_number_fields_of_transfers t).2.2.1.systems K
    obtain ⟨f, α, a, m, n, s, ⟨Y', u, -, s', -⟩, e⟩ := one t l ((h.irreducible t r Y β l M).1 i)
    obtain ⟨L, T, hl, -, W, lr, p, -⟩ := ((MainTheorems₃.partial_all_number_fields_of_transfers t).2.2.1.riemann K).2.2.1 f s.toFinset α fun v m => by_contra fun n => m ((Set.Finite.mem_toFinset _).2 n)
    refine ⟨2 * m + a, α, L, T, M.congr (e.mono fun v e => e.trans ?_), A.ex α (A.sat Y' α ⟨u, s'⟩).1, s.mono fun v s => (lr v).2 _ s, hl, W, fun two => p.elim id fun ⟨_, _, o, _⟩ => by omega⟩
    have z : (√(q v) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (q_pos v)).ne'
    have sq : (√(q v) : ℂ) ^ (2 : ℤ) = q v := by exact_mod_cast Real.sq_sqrt (q_pos v).le
    simp only [shift, scale, Multiset.map_map, zpow_add₀ z, zpow_mul, sq, zpow_natCast]
    exact Multiset.map_congr rfl fun _ _ => (mul_assoc ..).symm

end Steps
end GeneralLinearForms.Reciprocity
