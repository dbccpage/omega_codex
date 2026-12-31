import Gln.ArtinConjecture.AllFields.GaloisPoints.Properties
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
noncomputable section
namespace ArtinAllFields.Gal.Univ
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {R M k U V W : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {I : Ideal R}

theorem finrank_le_add [FiniteDimensional k U] (N : Submodule k W) [FiniteDimensional k N] (φ : V →ₗ[k] U) (ψ : V →ₗ[k] W)
    (h : ∀ v, φ v = 0 → ψ v ∈ N ∧ (ψ v = 0 → v = 0)) : finrank k V ≤ finrank k U + finrank k N := by
  by_cases f : FiniteDimensional k V; swap
  · simp [finrank_of_not_finite f]
  rw [← φ.finrank_range_add_finrank_ker]
  exact add_le_add (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective (f := ψ.restrict (p := φ.ker) fun v m => (h v m).1)
    ((injective_iff_map_eq_zero _).2 fun v e => Subtype.ext ((h v v.2).2 (congrArg Subtype.val e))))

theorem open_exists {ι : Sort*} {Φ : ι → Point R → Prop} (h : ∀ i, OpenOn I (Φ i)) : OpenOn I fun z => ∃ i, Φ i z := by
  choose J H using h
  exact ⟨⨆ i, J i, fun z l => by simp [H _ z l]⟩
theorem open_and {Φ Ψ : Point R → Prop} : OpenOn I Φ → OpenOn I Ψ → OpenOn I fun z => Φ z ∧ Ψ z := fun ⟨J, a⟩ ⟨K, c⟩ =>
  ⟨J ⊓ K, fun z l => by simp only [a z l, c z l, Ideal.IsPrime.inf_le (P := z.ker) inferInstance, not_or]⟩
theorem open_congr {Φ Ψ : Point R → Prop} (h : OpenOn I Φ) (e : ∀ z : Point R, I ≤ z.ker → (Ψ z ↔ Φ z)) : OpenOn I Ψ :=
  h.imp fun _ a z l => (e z l).trans (a z l)

def sol (z : Point R) (N : Set M) : Submodule z.k (M →ₗ[R] z.k) where
  carrier := {u | ∀ x ∈ N, u x = 0}
  zero_mem' := by simp
  add_mem' a c x h := by simp [a x h, c x h]
  smul_mem' r _ a x h := by simp [a x h]

theorem le_ker_sol {z : Point R} (l : I ≤ z.ker) {N : Set M} {u} (h : u ∈ sol z N) : Submodule.span R N ⊔ I • ⊤ ≤ u.ker :=
  sup_le (Submodule.span_le.2 h) (Submodule.smul_le.2 fun r m x _ => (u.map_smul r x).trans (mul_eq_zero_of_left (a := z.f r) (l m) _))

theorem open_sol_zero {N : Set M} {G : Submodule R M} (fg : G.FG) (h : Submodule.span R N ⊔ I • ⊤ ⊔ G = ⊤) :
    OpenOn I fun z => ∀ u ∈ sol z N, u = 0 := by
  set K := Submodule.span R N ⊔ I • ⊤
  have : Module.Finite R (M ⧸ K) := ⟨(Submodule.map_mkQ_eq_top K G).2 h ▸ fg.map _⟩
  refine ⟨annihilator R (M ⧸ K), fun z l => ⟨fun H a => ?_, fun H u m => ?_⟩⟩
  · have := (mem_support_iff_nontrivial_residueField_tensorProduct (M := M ⧸ K) ⟨z.ker, inferInstance⟩).1 (mem_support_iff_of_finite.2 a)
    obtain ⟨u, ne⟩ := exists_ne (0 : Dual z.ker.ResidueField (TensorProduct R z.ker.ResidueField (M ⧸ K)))
    let j := Ideal.ResidueField.liftₐ z.ker (Algebra.ofId R z.k) le_rfl fun x h => Ne.isUnit (a := z.f x) h
    obtain ⟨u, rfl⟩ := (LinearMap.liftBaseChangeEquiv z.ker.ResidueField).surjective u
    have := H (j.toLinearMap ∘ₗ u ∘ₗ K.mkQ) fun x m => by
      simp [(Submodule.Quotient.mk_eq_zero K).2 (Submodule.mem_sup_left (Submodule.subset_span m))]
    refine ne ((LinearEquiv.map_eq_zero_iff _).2 ?_)
    ext x
    simpa using LinearMap.congr_fun this x
  · obtain ⟨r, a, c⟩ := SetLike.not_le_iff_exists.1 H
    ext x
    have : u (r • x) = 0 := le_ker_sol l m ((Submodule.Quotient.mk_eq_zero K).1 (mem_annihilator.1 a (K.mkQ x)))
    rw [map_smul, Algebra.smul_def] at this
    exact (mul_eq_zero.1 this).resolve_left c

theorem finite_sol {z : Point R} {N : Set M} {s : Finset M} (h : ∀ u ∈ sol z (N ∪ s), u = 0) :
    FiniteDimensional z.k (sol z N) ∧ finrank z.k (sol z N) ≤ s.card := by
  let f : sol z N →ₗ[z.k] s → z.k := ⟨⟨fun u x => u.1 x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have i := (injective_iff_map_eq_zero f).2 fun u e => Subtype.ext (h _ fun x m => m.elim (u.2 x) fun m => congrFun e ⟨x, m⟩)
  exact ⟨.of_injective f i, by simpa using f.finrank_le_finrank_of_injective i⟩

theorem open_sol {N : Set M} {G : Submodule R M} (fg : G.FG) (h : Submodule.span R N ⊔ I • ⊤ ⊔ G = ⊤) :
    (∀ z : Point R, I ≤ z.ker → FiniteDimensional z.k (sol z N)) ∧ ∀ r, OpenOn I fun z => finrank z.k (sol z N) ≤ r := by
  classical
  have fin (z : Point R) (l : I ≤ z.ker) : FiniteDimensional z.k (sol z N) := by
    obtain ⟨s, rfl⟩ := fg
    refine (finite_sol (s := s) fun u m => ?_).1
    have := le_ker_sol l m
    rwa [Submodule.span_union, sup_right_comm, h, top_le_iff, LinearMap.ker_eq_top] at this
  refine ⟨fin, fun r => open_congr (open_exists fun s : Finset M => open_exists fun _ : s.card ≤ r => open_sol_zero (N := N ∪ s) fg
    (top_unique (h.ge.trans (by gcongr; exact Set.subset_union_left)))) fun z l => ⟨?_, fun ⟨s, a, c⟩ => (finite_sol c).2.trans a⟩⟩
  specialize fin z l
  clear h
  induction r using Nat.strong_induction_on generalizing N with | _ r ih
  intro le
  by_cases H : ∀ u ∈ sol z N, ∀ x, u x = 0
  · exact ⟨∅, by simp, by simpa [LinearMap.ext_iff] using H⟩
  push Not at H
  obtain ⟨u, m, x, ne⟩ := H
  have lt : sol z (insert x N) < sol z N := lt_of_le_not_ge (fun _ a y m => a y (.inr m)) fun a => ne (a m x (.inl rfl))
  have lt' := (Submodule.finrank_lt_finrank_of_lt lt).trans_le le
  obtain ⟨s, a, c⟩ := ih _ lt' (Submodule.finiteDimensional_of_le lt.le) le_rfl
  exact ⟨insert x s, (s.card_insert_le x).trans (a.trans_lt lt'), by simpa [Set.insert_union] using c⟩

theorem open_span (N : Set (Mat n R)) : OpenOn ⊥ fun z : Point R => Submodule.span z.k ((·.map z.f) '' N) = ⊤ := by
  refine open_congr (open_sol_zero (N := N) Module.Finite.fg_top (sup_top_eq _)) fun z _ => ?_
  let e := ((Matrix.stdBasis z.k (Fin (n + 1)) (Fin (n + 1))).constr (M' := z.k) z.k).symm.trans ((Matrix.stdBasis R _ _).constr z.k)
  have he (u) : e u = u.restrictScalars R ∘ₗ (Algebra.linearMap R z.k).mapMatrix := (Matrix.stdBasis R _ _).ext fun ⟨i, l⟩ => by
    simp only [e, LinearEquiv.trans_apply, Basis.constr_basis]
    simp [Matrix.stdBasis_eq_single]
  rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff, e.surjective.forall]
  refine forall_congr' fun u => imp_congr ?_ e.map_eq_zero_iff.symm
  rw [he, Submodule.mem_dualAnnihilator]
  exact (Submodule.span_le (p := LinearMap.ker u)).trans Set.image_subset_iff

section fib
variable (F n R) in
abbrev Forms : Type := Ω[R⁄ℤ] × (F.Prime × Fin (n + 1) × Fin (n + 1) →₀ R)
def fD (a : R) : Forms F n R := (KaehlerDifferential.D ℤ R a, 0)
def fM (v : F.Prime) (i l : Fin (n + 1)) : Forms F n R := (0, .single (v, i, l) 1)

inductive FibRel (P : GPt F n R) (J : Finset F.Prime) : Forms F n R → Prop
  | t (j) : FibRel P J (fD (P.t j))
  | tri (v i l) : Wild v → Out (up v) i l → FibRel P J (fM v i l)
  | off (v i l) : ¬ Wild v → v ∉ J → FibRel P J (fM v i l)
  | η (v i) : v ∈ J → FibRel P J (fD (P.η v i))
  | loc (v g i l) : Wild v ∨ v ∈ J → g ∈ Dec v → FibRel P J (fD ((P.loc v g).y i l) -
      ∑ a, cst P.t i a l • ((P.loc v g).y a l • fM v i a - (P.loc v g).y i a • fM v a l))

theorem fib_equiv (P : GPt F n R) (J) (z : Point R) : Nonempty (sol z {x | FibRel P J x} ≃ₗ[z.k] P.fib z.f J) := by
  let Θ : (Forms F n R →ₗ[R] z.k) →ₗ[z.k] (R → z.k) × (F.Prime → Mat n z.k) :=
    ⟨⟨fun u => (fun a => u (fD a), fun v => .of fun i l => u (fM v i l)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : Function.Injective Θ := fun u u' e => LinearMap.prod_ext
    (Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun a => congrArg (·.1 a) e))
    (by ext ⟨v, i, l⟩; exact congrArg (·.2 v i l) e)
  have br (u : Forms F n R →ₗ[R] z.k) (v) (y : Mat n R) (i l) : u (fD (y i l) - ∑ a, cst P.t i a l • (y a l • fM v i a - y i a • fM v a l)) = 0 ↔
      u (fD (y i l)) = algebraCommutator (z.f ∘ P.t) ((Θ u).2 v) (y.map z.f) i l := by
    simp only [map_sub, map_sum, map_smul, sub_eq_zero, algebraCommutator, Matrix.sub_apply, orderMul_apply, ← Finset.sum_sub_distrib, ← map_cst]
    refine Eq.congr_right (Finset.sum_congr rfl fun a _ => ?_)
    simp only [show ∀ i l, (Θ u).2 v i l = u (fM v i l) from fun _ _ => rfl, Algebra.smul_def, show algebraMap R z.k = z.f from rfl, Matrix.map_apply]; ring
  refine ⟨(Submodule.equivMapOfInjective Θ inj _).trans (.ofEq _ _ (le_antisymm ?_ fun d m => ?_))⟩
  · rintro _ ⟨u, h, rfl⟩
    let D := (u ∘ₗ LinearMap.inl R _ _).compDer (KaehlerDifferential.D ℤ R)
    exact ⟨⟨D.map_add, D.leibniz, Set.forall_mem_range.2 fun j => h _ (.t j)⟩, fun v w i l o => h _ (.tri v i l w o),
      fun v w a => Matrix.ext fun i l => h _ (.off v i l w a), fun v a i => h _ (.η v i a), fun v a g c i l => (br ..).1 (h _ (.loc v g i l a c))⟩
  obtain ⟨u, rfl⟩ : ∃ u, Θ u = d := ⟨(toDer (A := R) m.1).liftKaehlerDifferential.coprod (Finsupp.linearCombination R fun a => d.2 a.1 a.2.1 a.2.2), by
    ext <;> simp [Θ, fD, fM]; rfl⟩
  refine ⟨u, fun x h => ?_, rfl⟩
  cases h with
  | t j => exact m.1.2.2 _ ⟨j, rfl⟩
  | tri v i l w o => exact m.2.1 v w i l o
  | off v i l w a => exact congrFun₂ (m.2.2.1 v w a) i l
  | η v i a => exact m.2.2.2.1 v a i
  | loc v g i l a c => exact (br ..).2 (m.2.2.2.2 v a g c i l)

theorem open_fib [h : FFinite p R] (P : GPt F n R) (J) : (∀ z : Point R, (p : R) ∈ z.ker → FiniteDimensional z.k (P.fib z.f J)) ∧
    ∀ r, OpenOn (.span {(p : R)}) fun z => finrank z.k (P.fib z.f J) ≤ r := by
  obtain ⟨s, hs⟩ := h.out
  let G : Set (Forms F n R) := fD '' s ∪ Set.image2 (fun v (a : _ × _) => fM v a.1 a.2) ↑((wildLev F).primes ∪ J) .univ
  refine (open_sol (I := .span {(p : R)}) (N := {x | FibRel P J x}) (Submodule.fg_span (s := G)
    ((s.finite_toSet.image _).union ((Finset.finite_toSet _).image2 _ Set.finite_univ))) ?_).imp (fun H z m => ?_) fun H r =>
    open_congr (H r) fun z _ => by rw [(fib_equiv P J z).some.finrank_eq]
  swap
  · have := H z ((Ideal.span_singleton_le_iff_mem _).2 m)
    exact (fib_equiv P J z).some.finiteDimensional
  refine top_unique (le_of_forall_ge fun K l => ?_)
  simp only [sup_le_iff, Submodule.span_le] at l
  rw [← LinearMap.sup_range_inl_inr, sup_le_iff, LinearMap.range_le_iff_comap, LinearMap.range_le_iff_comap]
  constructor
  · have a (x) : (p : R) • x ∈ K.comap (LinearMap.inl R _ _) := by
      rw [Submodule.mem_comap, map_smul]; exact l.1.2 (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)
    have c (x) (m : x ∈ s) : KaehlerDifferential.D ℤ R x ∈ K.comap (LinearMap.inl R _ _) := l.2 (.inl ⟨x, m, rfl⟩)
    generalize K.comap (LinearMap.inl R _ _) = L at a c
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hx := hs.ge (Subring.mem_top x)
    induction hx using Subring.closure_induction with
    | mem x hx =>
      obtain hx | ⟨x, y, rfl⟩ := hx
      · exact c x hx
      · rw [map_add, Derivation.leibniz_pow, Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul R]
        exact L.add_mem (a _) (a _)
    | zero => simp
    | one => simp
    | add x y _ _ a c => simpa using L.add_mem a c
    | neg x _ a => simpa using a
    | mul x y _ _ a c => simpa using L.add_mem (L.smul_mem x c) (L.smul_mem y a)
  · refine (Submodule.eq_top_iff_forall_basis_mem Finsupp.basisSingleOne).2 fun ⟨v, i, k⟩ => show fM v i k ∈ K from ?_
    by_cases m : v ∈ (wildLev F).primes ∪ J
    · exact l.2 (.inr ⟨v, m, (i, k), trivial, rfl⟩)
    · rw [Finset.mem_union, mem_wildLev, not_or] at m
      exact l.1.1 (.off v i k m.1 m.2)
end fib

theorem conj_of_frob [IsCNL R] [ResFin p R] [Algebra R k] (hp : (p : k) = 0) {P : GPt F n R} (h : IsPt b S R P) {d}
    (hd : d ∈ Der (algebraMap R k) (Set.range P.t)) {v} (hv : Deep v) (hη : ∀ i, d (P.η v i) = 0) {m : Mat n k}
    (hφ : (P.x (frob v)).y.map d = algebraCommutator (algebraMap R k ∘ P.t) m ((P.x (frob v)).y.map (algebraMap R k))) {g} (hg : g ∈ Dec v) :
    (P.x g).y.map d = algebraCommutator (algebraMap R k ∘ P.t) m ((P.x g).y.map (algebraMap R k)) := by
  obtain ⟨D, rfl⟩ : ∃ D : Derivation ℤ R k, ⇑D = d := ⟨toDer hd, rfl⟩
  set t := algebraMap R k ∘ P.t
  have c0 (i a l) : D (cst P.t i a l) = 0 := Finset.prod_induction _ (D · = 0) (fun _ _ a c => by simp [a, c]) (by simp) fun j _ => by
    split_ifs; exacts [hd.2.2 _ ⟨j, rfl⟩, by simp]
  let π : Mat n R →+ Ot t := (Ot.of t).toAddMonoidHom.comp (algebraMap R k).toAddMonoidHom.mapMatrix
  let δ : Mat n R →+ Ot t := (Ot.of t).toAddMonoidHom.comp D.toAddMonoidHom.mapMatrix
  have πm (x y) : π (triangularAlgebraMul P.t x y) = π x * π y := map_orderMul P.t (algebraMap R k) x y
  have π1 : π 1 = 1 := Matrix.map_one (algebraMap R k) (map_zero _) (map_one _)
  have δm (x y) : δ (triangularAlgebraMul P.t x y) = δ x * π y + π x * δ y := by
    show (triangularAlgebraMul P.t x y).map D = triangularAlgebraMul t (x.map D) (y.map (algebraMap R k)) + triangularAlgebraMul t (x.map (algebraMap R k)) (y.map D)
    ext i l
    simp only [Matrix.map_apply, Matrix.add_apply, orderMul_apply, map_sum, ← Finset.sum_add_distrib, D.leibniz, c0, Algebra.smul_def, map_mul, map_cst, t]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Mat n R →+ Ot t, ∀ y, Δ y = δ y - (Ot.of t m * π y - π y * Ot.of t m) :=
    ⟨δ - (AddMonoidHom.mulLeft (Ot.of t m) - .mulRight (Ot.of t m)).comp π, fun _ => rfl⟩
  have iff (y) : Δ y = 0 ↔ y.map D = algebraCommutator t m (y.map (algebraMap R k)) := by rw [hΔ, sub_eq_zero]; rfl
  have Δm (x y) : Δ (triangularAlgebraMul P.t x y) = Δ x * π y + π x * Δ y := by simp only [hΔ, πm, δm]; noncomm_ring
  have Δ1 : Δ 1 = 0 := by simpa [π1] using Δm 1 1
  let H : Subgroup F.G :=
    { carrier := {g | Δ (P.x g).y = 0}
      one_mem' := by simp [h.one, Δ1]
      mul_mem' := fun (a : _ = _) (c : _ = _) => by simp [h.mul, Δm, a, c]
      inv_mem' := fun {g} (a : _ = _) => by
        have := congrArg (· * π (P.x g⁻¹).y) (Δm (P.x g⁻¹).y (P.x g).y)
        simp only [a, mul_zero, add_zero, mul_assoc, ← πm, ← groupMul_y_eq_algebraMul, ← h.mul] at this
        simpa [h.one, Δ1, π1] using this.symm }
  have cl : IsClosed (H : Set F.G) := by
    have c (i l) := (h.cont_y i l).algebraMap k
    show IsClosed {g | Δ (P.x g).y = 0}
    simp only [iff, ← Matrix.ext_iff, Set.setOf_forall, algebraCommutator, Matrix.sub_apply, orderMul_apply, Matrix.map_apply]
    exact isClosed_iInter fun i => isClosed_iInter fun l => (isCont_der (p := p) (by simp [hp]) hd (h.cont_y i l)).isClosed_eq
      (.sub (.sum _ fun _ _ => .mul (.const _) (c _ _)) (.sum _ fun _ _ => .mul (.mul (.const _) (c _ _)) (.const _)))
  have f : frob v ∈ H := (iff _).2 hφ
  have τ : Δ (P.x (tau v)).y = 0 := by
    have f' : Δ (P.x (frob v ^ b.deg v)).y = 0 := H.pow_mem f _
    have o (i : ℕ) : Δ (opow P.t ((P.x (frob v ^ b.deg v)).y - 1) i) = 0 := by
      induction i with
      | zero => simpa
      | succ i ih => simp [opow_succ, Δm, ih, f', Δ1]
    rw [h.chart v hv, map_add, Δ1, zero_add, orderPolyShift, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    specialize o i
    rw [iff, algebraCommutator] at o ⊢
    rw [Matrix.map_smul' _ _ _ (map_mul (algebraMap R k)), orderMul_smul, smul_orderMul, ← smul_sub, ← o]
    ext
    simp only [Matrix.map_apply, Matrix.smul_apply]
    simp [hη, Algebra.smul_def]
  exact (iff _).1 ((Subgroup.mem_map_iff_mem (K := H) F.G.subtype_injective).1 (hv.marked.toIsOver.D_le (K := F.K) (H := H.map F.G.subtype)
    (F.K.isClosed.isClosedMap_subtype_val _ cl) ⟨_, τ, rfl⟩ ⟨_, f, rfl⟩ (Subgroup.mem_inf.2 ⟨hg, g.2⟩)))

theorem fib_anti [IsCNL R] [ResFin p R] {z : Point R} (hp : (p : R) ∈ z.ker) {P : GPt F n R} (h : IsPt b S R P) {J J'} (l : J' ⊆ J)
    (hJ : ∀ v ∈ J, Wild v ∨ Deep v) : finrank z.k (P.fib z.f J') ≤ finrank z.k (P.fib z.f J) + (n + 1) * tamePrimeCount (J \ J') := by
  have := isFFinite p R
  have fin (J) := (open_fib P J).1 z hp
  obtain ⟨Q, e, hQ⟩ : ∃ Q : Finset F.Prime, tamePrimeCount (J \ J') = Q.card ∧ ∀ v, v ∈ Q ↔ (v ∈ J ∧ v ∉ J') ∧ ¬ Wild v := ⟨_, rfl, by simp⟩
  let φ : P.fib z.f J' × (Q → Mat n z.k) →ₗ[z.k] Q → Mat n z.k × (Fin (n + 1) → z.k) :=
    ⟨⟨fun d v => ((P.x (frob v.1)).y.map d.1.1.1 - algebraCommutator (z.f ∘ P.t) (d.2 v) ((P.x (frob v.1)).y.map z.f), fun i => d.1.1.1 (P.η v i)),
      fun _ _ => by ext <;> simp [algebraCommutator, orderMul_add, add_orderMul]; ring⟩, fun _ _ => by ext <;> simp [algebraCommutator, orderMul_smul, smul_orderMul]; ring⟩
  let ψ : P.fib z.f J' × (Q → Mat n z.k) →ₗ[z.k] (R → z.k) × (F.Prime → Mat n z.k) :=
    ⟨⟨fun d => (d.1.1.1, fun v => if m : v ∈ Q then d.2 ⟨v, m⟩ else d.1.1.2 v),
      fun _ _ => Prod.ext rfl (funext fun v => by by_cases m : v ∈ Q <;> simp [m])⟩, fun _ _ => Prod.ext rfl (funext fun v => by by_cases m : v ∈ Q <;> simp [m])⟩
  have := finrank_le_add (P.fib z.f J) φ ψ fun d e => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := d.1.2
    have pos {v} (m : v ∈ Q) : (ψ d).2 v = d.2 ⟨v, m⟩ := dif_pos m
    have neg {v} (m : v ∉ Q) : (ψ d).2 v = d.1.1.2 v := dif_neg m
    have η {v} (m : v ∈ Q) (i) : d.1.1.1 (P.η v i) = 0 := congrArg (fun x => (x ⟨v, m⟩).2 i) e
    refine ⟨⟨a1, fun v w => ?_, fun v w m => ?_, fun v m i => ?_, fun v c g hg => ?_⟩, fun e => ?_⟩
    · rw [neg (by simp [hQ, w])]; exact a2 v w
    · rw [neg (by simp [hQ, m])]; exact a3 v w fun a => m (l a)
    · by_cases w : Wild v
      · rw [h.η_zero v fun a => a.1.not_wild w]; exact (toDer (A := R) a1).map_zero
      by_cases m' : v ∈ J'
      exacts [a4 v m' i, η ((hQ v).2 ⟨⟨m, m'⟩, w⟩) i]
    · by_cases m : v ∈ Q
      · obtain ⟨⟨j, -⟩, w⟩ := (hQ v).1 m
        rw [pos m, GPt.loc, h.k_tame v w, one_unipotentConj]
        exact congrFun₂ (conj_of_frob (by simpa using hp) h a1 ((hJ v j).resolve_left w) (η m) (sub_eq_zero.1 (congrArg (fun x => (x ⟨v, m⟩).1) e)) hg)
      · rw [neg m]; exact a5 v (or_iff_not_imp_left.2 fun w => by_contra fun a => m ((hQ v).2 ⟨⟨c.resolve_left w, a⟩, w⟩)) g hg
    · refine Prod.ext (Subtype.ext (Prod.ext (congrArg (·.1) e :) (funext fun v => ?_))) (funext fun v => (pos v.2).symm.trans (congrArg (·.2 v.1) e))
      by_cases m : v ∈ Q
      exacts [a3 v ((hQ v).1 m).2 ((hQ v).1 m).1.2, (neg m).symm.trans (congrArg (·.2 v) e)]
  simp [finrank_pi_fintype] at this
  rw [e]; linarith

theorem fib_comap {R' : Type} [CommRing R'] (P : GPt F n R') {π : R' →+* R} (su : Function.Surjective π) {s : Finset R'}
    (hs : RingHom.ker π = .span s) (f : R →+* k) (J) (_ : FiniteDimensional k ((P.map π).fib f J)) :
    finrank k (P.fib (f.comp π) J) ≤ s.card + finrank k ((P.map π).fib f J) := by
  choose σ hσ using id su
  have := finrank_le_add (V := P.fib (f.comp π) J) (U := s → k) ((P.map π).fib f J) ⟨⟨fun d a => d.1.1 a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      ⟨⟨fun d => (fun a => d.1.1 (σ a), d.1.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩ <| by
    rintro ⟨⟨d, m⟩, ⟨ad, mu, a1⟩, a2, a3, a4, a5⟩ e
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at ad mu e ⊢
    have z (x) (h : x ∈ Ideal.span (s : Set R')) : d x = 0 := by
      induction h using Submodule.span_induction with
      | mem x h => exact congrFun e ⟨x, h⟩
      | zero => simpa using ad 0 0
      | add x y _ _ a c => simp [ad, a, c]
      | smul x y h a => simp [mu, a, RingHom.mem_ker.1 (hs.ge h)]
    have K (x) : d (σ (π x)) = d x := by rw [← sub_add_cancel (σ (π x)) x, ad, z _ (hs.le (by simp [hσ])), zero_add]
    refine ⟨⟨⟨su.forall₂.2 fun x y => by simp only [← map_add, K, ad], su.forall₂.2 fun x y => by simp only [← map_mul, K, mu]; rfl,
      Set.forall_mem_range.2 fun j => (K _).trans (a1 _ ⟨j, rfl⟩)⟩, a2, a3, fun v h i => (K _).trans (a4 v h i), fun v h g hg i l => ?_⟩,
      fun e => Subtype.ext (Prod.ext (funext fun x => (K x).symm.trans (congrArg (·.1 (π x)) e)) (congrArg (·.2) e :))⟩
    rw [GPt.loc_map]
    exact (K _).trans (a5 v h g hg i l)
  simpa using this

theorem eq_of_pow_eq [IsLocalRing R] (f : R →+* k) (hp : (p : k) = 0) {x y : R} (hx : residue R x = 1) (hy : residue R y = 1) {m : ℕ} (hm : m ≠ 0)
    (e : f x ^ m = f y ^ m) : f x = f y := by
  have pr : p.Prime := Fact.out
  have := (CharP.charP_iff_prime_eq_zero pr).2 hp
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero pr).2 ((residue_eq_zero_iff (p : R)).2 fun u => by simpa [hp] using u.map f)
  obtain ⟨a, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p pr.ne_one
  rw [pow_mul', pow_mul'] at e
  have u : IsUnit (∑ i ∈ .range m, x ^ i * y ^ (m - 1 - i)) := (residue_ne_zero_iff_isUnit _).1 (by simpa [hx, hy, CharP.cast_eq_zero_iff _ p] using nd)
  rw [← sub_eq_zero, ← (u.map f).mul_right_eq_zero, ← map_sub, ← map_mul, geom_sum₂_mul, map_sub, map_pow, map_pow, sub_eq_zero]
  exact (iterateFrobenius k p a).injective e

open Polynomial in
theorem mem_adjoin_pow {t : Fin n → k} (ht : t = 0) (y : Mat n k) {m : ℕ} (h : Function.Injective fun i => y i i ^ m) :
    Ot.of t y ∈ Algebra.adjoin k {Ot.of t y ^ m} := by
  subst ht
  obtain ⟨q, hq⟩ : ∃ q : k[X], ∀ i, q.eval (y i i ^ m) = y i i :=
    ⟨_, fun i => Lagrange.eval_interpolate_at_node (fun i => y i i) h.injOn (Finset.mem_univ i)⟩
  have : (toMat 0 y).charpoly ∣ q.comp (X ^ m) - X := by
    rw [Matrix.charpoly_of_upperTriangular]
    · simp only [toMat_apply, wt_self, one_mul]
      exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C (.of_comp (f := (· ^ m)) h)) fun i => dvd_iff_isRoot.2 (by simp [hq])
    · intro i l (o : l < i)
      rw [toMat_apply, wt, Finset.prod_eq_zero (Finset.mem_univ (⟨l, by omega⟩ : Fin n)), zero_mul]
      exact if_pos ⟨le_rfl, o⟩
  have := aeval_eq_zero_of_dvd_aeval_eq_zero this (Ot.aeval_charpoly 0 y)
  simp only [map_sub, aeval_comp, map_pow, aeval_X, sub_eq_zero] at this
  simpa only [this] using aeval_mem_adjoin_singleton k (p := q) (Ot.of 0 y ^ m)

theorem universalPoint_map_residue : (upt n b S).map (residue _) = b.o n _ := ext_coord fun c => by
  rw [GPt.coord_map, ← map_o (residue (Y n b S))]; exact Ideal.Quotient.eq.2 ((isLocPt_universalPoint n b S).3 c)

theorem χ_eq_of_pow {z : Point (Y n b S)} (hp : (p : Y n b S) ∈ z.ker) {m : ℕ} (hm : m ≠ 0) {i l g} (e : z.pt.χ i g ^ m = z.pt.χ l g ^ m) :
    z.pt.χ i g = z.pt.χ l g :=
  have this (i) : residue _ ((upt n b S).χ i g) = 1 := by rw [← GPt.χ_map, universalPoint_map_residue]; exact Matrix.one_apply_eq i
  eq_of_pow_eq (p := p) z.f (by simpa using hp) (this i) (this l) hm e

def χHom {A : Type} [CommRing A] [Algebra A R] {P : GPt F n R} (h : IsFlagged S A P) (t : P.t = 0) (i : Fin (n + 1)) : F.G →* R where
  toFun := P.χ i
  map_one' := by simp [GPt.χ, h.one]
  map_mul' g k := by
    simp only [GPt.χ, h.mul, groupMul_y_eq_algebraMul, orderMul_apply, t]
    rw [Fintype.sum_eq_single i fun a ne => by rw [cst_zero, if_neg (by omega)]; simp]; simp

end ArtinAllFields.Gal.Univ
