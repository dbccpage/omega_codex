import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.ReciprocitySteps

open NumberField Filter RamanujanSelberg Polynomial
noncomputable section
namespace GeneralLinearForms.Fields.SingleFieldReciprocity
open GeneralLinearForms.Reciprocity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

section
open Matrix
open GeneralLinearForms.LanglandsGroupStatements (pol)
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial)
open FiniteCoverTheory.Join (Identifies under)
open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems MotiveRepresentation Back
theorem motiveAt (t : GlobalAt K) {k : IntermediateField ℚ Qbar} [NumberField k] (e : k ≃+* K) {S : System k ℓ} {ι} (U : Motive S ι) :
    ∃ (α : Sys K) (n a : ℕ), Algebraic α n a ∧ FiniteCoverTheory.Join.Matches e α a U.char := by
  obtain ⟨L, _, _, Θ, Z, N, ι, hE, hA, hI⟩ := group
  obtain ⟨-, -, hw, hc⟩ := t.covers
  obtain ⟨⟨Λ⟩, -⟩ := hc.group L Θ Z N hE hA
  obtain ⟨L', _, _, _, T, -, m, named⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := T.ground.large
  obtain ⟨Λ', n⟩ := named K k e
  obtain ⟨a, w, α, M, d, ρ, still, eig⟩ := FiniteCoverTheory.Join.exists_carried U n
  obtain ⟨z, c, -, eq, same⟩ := FiniteCoverTheory.Join.exists_relabel (FiniteCoverTheory.Join.symm_id m) Λ' Λ
  refine ⟨α, d, a, ((hw hE hA hI Λ).2 α d a).1 ⟨ρ.comp c, (FiniteCoverTheory.Main.integral hE hA hI K Λ d a _ α (same eig) (fun s x h => still s (c x) ?_)
    (.inl (M.isWeil w))).1, same eig⟩, M⟩
  rw [eq, h, ← Z.real_comm, mul_inv_cancel_right]

theorem backAt (t : GlobalAt K) (j : PadicAlgCl ℓ ≃+* ℂ) : St_back K j := by
  rintro d r ⟨u, n, V, i, d', r', occ⟩
  obtain ⟨k, _, ⟨e⟩⟩ := FiniteCoverTheory.Join.exists_subfield K
  obtain ⟨g, hg⟩ := FiniteCoverTheory.Join.exists_identifies e
  obtain ⟨S, s⟩ := system hg V i
  have c := isChar_char (carry j g r.toMonoidHom)
  have c' := isChar_char (carry j g r')
  have sum : S.char (j.toRingHom.comp (algebraMap ℚ_[ℓ] _)) = char (carry j g r.toMonoidHom) + char (carry j g r') := by
    funext σ
    by_cases m : σ ∈ k.fixingSubgroup
    · lift σ to k.fixingSubgroup using m
      obtain ⟨σ, rfl⟩ := g.surjective σ
      rw [System.char, S.f_eq_char, Pi.add_apply, char_coe, char_coe, char_coe, carry_apply, carry_apply]
      refine (congrArg _ (s σ)).trans ((congrArg j (occ σ)).trans ?_)
      simp [trace]
    · rw [(S.isChar _).eq_zero m, (c.add c').eq_zero m]
  obtain ⟨l, hl⟩ := Quot.exists_rep (pieces k.fixingSubgroup (char (carry j g r.toMonoidHom)))
  have key (i : Fin l.length) : ∃ (α : Sys K) (n a : ℕ), Algebraic α n a ∧ FiniteCoverTheory.Join.Matches e α a l[i.1] := by
    obtain ⟨U, h⟩ := (Links.mem_pieces (S := S) (ι := j.toRingHom.comp (algebraMap ℚ_[ℓ] _)) (u := l[i.1])).1 <| by
      rw [sum, c.pieces_add c', ← hl]; exact Multiset.mem_add.2 (.inl (List.getElem_mem _))
    exact h ▸ motiveAt t e U
  choose α m a alg M using key
  refine ⟨_, α, m, a, alg, ?_⟩
  filter_upwards [u, eventually_all.2 M] with v ⟨P, u⟩ M 𝔓 p o σ
  refine ⟨(u 𝔓 p o σ).1, fun x => ?_⟩
  have f := (frob_iff hg v σ).1 ⟨𝔓, p, o, x⟩
  have := c.eigen_eq_bind (g σ).2
  rw [eigen_char, carry_apply, charpoly_map, ← hl] at this
  rw [charpoly_eq j]
  congr 2
  refine this.trans ?_
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => M i _ f)
  rw [Fin.sum_univ_fun_getElem l fun x => eigen x (g σ).1]
  simp [Multiset.bind, Multiset.join]

end

open GeneralLinearForms.LanglandsGroupStatements (OfWeight pol)
open FiniteCoverTheory.Statement (HasPolynomial polynomial)
variable {j : PadicAlgCl ℓ ≃+* ℂ} {d : ℕ}
section
variable (t : GlobalAt K) (h : Steps K j)
include t h
theorem pieces {Y : RealIsobaricSum K} {β} (l : IsLAlgebraicWith Y β) : ∃ (u : ∀ i, Rep K (PadicAlgCl ℓ) (Y.f i).n) (b : Fin Y.r → Sys K),
    (∀ i, Irreducible (u i) ∧ Arithmetic (u i) ∧ Matches j (u i) (b i)) ∧ β =ᶠ[cofinite] ∑ i, b i := by
  obtain ⟨_, tw, -, T⟩ := h.tate
  obtain ⟨α, a, m, H, e⟩ := splitAt t Y β l
  have (i : Fin Y.r) : ∃ u : Rep K (PadicAlgCl ℓ) (Y.f i).n, Irreducible u ∧ Arithmetic u ∧ Matches j u (shift (m i) (scale (a i) (α i))) := by
    obtain ⟨d, r, irr, ⟨un, int⟩, M⟩ := h.mot _ _ ((h.par _ _ _ (H i).1 (H i).2.1).2 ℓ _)
    obtain rfl := h.tr.card d (Y.f i).n r _ M ((H i).1.mono fun v s => by simpa [scale] using s.1)
    obtain ⟨-, -, a, -, b, c⟩ := (T _ r).2 (m i)
    exact ⟨_, a irr, b ⟨un, 0, int⟩, (c j).1 _ M⟩
  choose u hu using this
  exact ⟨u, _, hu, e⟩

theorem attached {Y : RealIsobaricSum K} {β} (l : IsLAlgebraicWith Y β) : ∃ r : Rep K (PadicAlgCl ℓ) Y.rank, Semisimple r ∧ Arithmetic r ∧ Matches j r β := by
  obtain ⟨u, b, hu, e⟩ := pieces t h l
  obtain ⟨r, s, a, -, p⟩ := h.sum _ _ u
  refine ⟨r, s fun i => (hu i).1.semisimple, a fun i => (hu i).2.1, Matches.congr ?_ e.symm⟩
  refine (eventually_all.2 fun i => (hu i).2.2).mono fun v H => ?_
  rw [Finset.sum_apply, pol_sum, Polynomial.map_prod]
  exact p v _ H

theorem irreducible (r : Rep K (PadicAlgCl ℓ) d) (Y β) (l : IsLAlgebraicWith Y β) (m : Matches j r β) : Irreducible r ↔ Y.r = 1 := by
  obtain ⟨u, b, hu, e⟩ := pieces t h l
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
    obtain ⟨r, s, a, m⟩ := attached t h l
    exact ⟨⟨r, a, (e r Y β s l m).2 p⟩, m⟩
  · rintro ⟨r, a, q⟩
    obtain ⟨Y, β, l, n, m⟩ := h.onto r a
    exact ⟨⟨(Y, β), l, n, (e r Y β (s r q) l m).1 q⟩, m⟩
  · exact h.unique _ _ _ (s _ r.2.2) (s _ r'.2.2) (m.congr a) m'
  · exact h.tr.inj _ r'.1 _ _ (m.mono fun v => h.tr.iso _ _ _ _ _ b) m'

omit h in
theorem one {Y : RealIsobaricSum K} {β} (l : IsLAlgebraicWith Y β) (o : Y.r = 1) : ∃ (f : Form K) (α : Sys K) (a : ℕ) (m : ℤ), f.n = Y.rank ∧ (∀ᶠ v in cofinite, Sat v f.φ (α v)) ∧
    Algebraic α f.n a ∧ β =ᶠ[cofinite] shift m (scale a α) := by
  obtain ⟨α, a, m, H, e⟩ := splitAt t Y β l
  obtain ⟨_, f, x⟩ := Y
  subst o
  exact ⟨f 0, α 0, a 0, m 0, by simp [RealIsobaricSum.rank], (H 0).1, algebraic_one _ (H 0).1 (H 0).2.1, e.trans (.of_eq (Fin.sum_univ_one _))⟩

theorem ontoPure (d : ℕ) (β : Sys K) : IsPureWeilSystem β → (∀ j' : PadicAlgCl ℓ ≃+* ℂ, ∃ r : Rep K (PadicAlgCl ℓ) d, Matches j' r β) → ∃ Y, IsLAlgebraicWith Y β ∧ Y.rank = d := by
  rintro ⟨α, a, m, w, e⟩ H
  obtain ⟨_, tw, -, T⟩ := h.tate
  have e : shift m β =ᶠ[cofinite] scale a α := e.mono fun v e => (pol_inj ((polynomial_eq ..).symm.trans e)).symm
  have alg := ((weakAt t).onePrime α d a ℓ).2 ⟨w, h.adic d a α w fun j' => (H j').elim fun r M => ⟨_, ((((T d r).2 m).2.2.2.2.2 j').1 _ M).congr e⟩⟩
  obtain ⟨Y, l⟩ := h.join 1 (fun _ => α) (fun _ => d) (fun _ => a) (-m) fun _ => alg
  have l : IsLAlgebraicWith Y β := l.congr (e.mono fun v e => by
    rw [Fin.sum_univ_one, ← shift_shift m β]; exact congrArg (Multiset.map _) e.symm)
  obtain ⟨r, M⟩ := H j
  exact ⟨Y, l, (h.tr.card _ _ _ _ M (l.1.mono fun _ => card_sat)).symm⟩

theorem bijection : Bijection K j where
  cuspidal d := classes t h (fun _ i => i.semisimple) fun r Y β _ => irreducible t h r Y β
  isobaric d := classes t h (fun _ s => s) fun _ _ _ s _ _ => ⟨fun _ => trivial, fun _ => s⟩
  members := h.members
  unique _ := h.unique
  irreducible _ := irreducible t h
  onto _ := h.onto
  integral m d V i := by
    obtain ⟨r, a, H⟩ := h.tr.base m d V i
    obtain ⟨Y, β, l, n, M⟩ := h.onto r a
    exact ⟨Y, β, l, n, H β M⟩
  pure Y β l o := by
    obtain ⟨f, α, a, m, -, -, alg, e⟩ := one t l o
    refine ⟨α, a, -m, (((weakAt t).compatible _ _ _).1 alg).1, e.mono fun v e => ?_⟩
    rw [polynomial_eq, e]
    exact congrArg pol (congrFun (shift_shift m _) v).symm
  ontoPure := ontoPure t h
  ontoRational d r β p M ρ := ontoPure t h d β p fun j' => ⟨r, (Eventually.and M ρ).mono fun v ⟨M, P, e⟩ => by
    rw [← e, Polynomial.map_map] at M ⊢
    rwa [RingHom.ext_rat ((j'.symm : ℂ →+* PadicAlgCl ℓ).comp _) ((j.symm : ℂ →+* PadicAlgCl ℓ).comp (algebraMap ℚ ℂ))]⟩
  riemann d r a i := by
    obtain ⟨Y, β, l, rfl, M⟩ := h.onto r a
    have A := t.systems
    obtain ⟨f, α, a, m, n, s, ⟨Y', u, -, s', -⟩, e⟩ := one t l ((irreducible t h r Y β l M).1 i)
    obtain ⟨L, T, hl, -, W, lr, p, -⟩ := t.riemann.2.2.1 f s.toFinset α fun v m => by_contra fun n => m ((Set.Finite.mem_toFinset _).2 n)
    refine ⟨2 * m + a, α, L, T, M.congr (e.mono fun v e => e.trans ?_), A.ex α (A.sat Y' α ⟨u, s'⟩).1, s.mono fun v s => (lr v).2 _ s, hl, W, fun two => p.elim id fun ⟨_, _, o, _⟩ => by omega⟩
    have z : (√(q v) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (q_pos v)).ne'
    have sq : (√(q v) : ℂ) ^ (2 : ℤ) = q v := by exact_mod_cast Real.sq_sqrt (q_pos v).le
    simp only [shift, scale, Multiset.map_map, zpow_add₀ z, zpow_mul, sq, zpow_natCast]
    exact Multiset.map_congr rfl fun _ _ => (mul_assoc ..).symm

end

theorem reciprocity (t : GlobalAt K) : Weak K ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ ∀ j : PadicAlgCl ℓ ≃+* ℂ, Bijection K j :=
  ⟨weakAt t, fun ℓ _ => ⟨SteinbergRankThree.Full.nonempty_ringEquiv ℓ, fun j =>
    bijection t ⟨brauer_nesbitt₂, members K, parAt t, s_join K, s_tr K j, s_sum K ℓ, s_tate K ℓ, s_adic K ℓ, motiveRepresentation_holds K j, backAt t j⟩⟩⟩

end GeneralLinearForms.Fields.SingleFieldReciprocity
