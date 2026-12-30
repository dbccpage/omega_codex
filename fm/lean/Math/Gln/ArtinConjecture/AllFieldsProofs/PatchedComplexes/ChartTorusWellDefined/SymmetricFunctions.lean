import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartLocalOperators.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.SymmetricTorusOperators
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx ArtinAllFieldsProofs.ChartLocalHeckeOperators
variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

theorem diag_val (t : Fin N → (Af K)ˣ) : (diag t : GA K N).val = Matrix.diagonal fun k => (t k : Af K) := rfl

theorem part_val {B : Type} [Ring B] [Algebra (Af K) B] (T : Set (Pl K)) (x : Bˣ) :
    (part T x).val = idem T • x.val + idem Tᶜ • (1 : B) := rfl

theorem part_diag (T : Set (Pl K)) (t : Fin N → (Af K)ˣ) (ht : ∀ k, part T (t k) = t k) : part T (diag t : GA K N) = diag t := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rcases eq_or_ne a b with rfl | ne
  · have e := congrArg Units.val (ht a)
    rw [part_val] at e
    simpa [part_val, diag_val] using e
  · simp [part_val, diag_val, ne]

theorem part_idem {B : Type} [Ring B] [Algebra (Af K) B] (T : Set (Pl K)) (x : Bˣ) : part T (part T x) = part T x := by
  rw [part_part, Set.inter_self]

theorem diag_mem (v : Pl K) (t : Fin N → (Af K)ˣ) :
    atPlace₂ v (diag t) ∈ ArtinAllFields.Loc.monomials (Fin N) (v.adicCompletion K) := by
  refine ⟨fun k => Units.map (ev v).toMonoidHom (t k), 1, ?_⟩
  rw [map_one, mul_one]
  refine Units.ext (Matrix.ext fun a b => ?_)
  rcases eq_or_ne a b with rfl | ne
  · simp [diag_val, ArtinAllFields.Loc.diag]
  · simp [diag_val, ArtinAllFields.Loc.diag, ne]

theorem perm_mem (v : Pl K) (s : GA K N) (σ : Equiv.Perm (Fin N)) (hs : s.val = σ.permMatrix _) :
    atPlace₂ v (part {v} s) ∈ ArtinAllFields.Loc.monomials (Fin N) (v.adicCompletion K) := by
  refine ⟨1, σ.symm, ?_⟩
  rw [map_one, one_mul]
  refine Units.ext (Matrix.ext fun a b => ?_)
  simp [part_val, hs, ArtinAllFields.Loc.perm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, ArtinSoluble.Z.K.Ad.ev_idem,
    Equiv.eq_symm_apply, apply_ite (ev v)]

theorem perm_diag (v : Pl K) (s : GA K N) (σ : Equiv.Perm (Fin N)) (hs : s.val = σ.permMatrix _)
    (t : Fin N → (Af K)ˣ) (ht : ∀ k, part {v} (t k) = t k) :
    part {v} s * diag t = diag (fun k => t (σ k)) * part {v} s := by
  have h0 : ∀ k, idem ({v}ᶜ : Set (Pl K)) * (t k : Af K) = idem ({v}ᶜ : Set (Pl K)) := fun k => by
    have e := congrArg Units.val (ht k)
    rw [part_val] at e
    rw [← e, smul_eq_mul, smul_eq_mul, mul_one, mul_add, ← mul_assoc, idem_mul, idem_mul]
    simp
  refine Units.ext (Matrix.ext fun a b => ?_)
  simp only [Units.val_mul, diag_val, Matrix.mul_diagonal, Matrix.diagonal_mul, part_val, hs, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, smul_eq_mul]
  rw [add_mul, mul_add]
  congr 1
  · split_ifs with e
    · subst e; ring
    · simp
  · split_ifs with e
    · subst e; rw [mul_one, h0, mul_comm, h0]
    · simp

theorem comm_of_ne (h : IsChart p g η I) {j j' : ι} (ne : j ≠ j') {x y : GA K N} (hx : part {(g j).w} x = x)
    (hy : part {(g j').w} y = y) : Commute (hk N R (iwQ p N g) x) (hk N R (iwQ p N g) y) :=
  (hecke_mul_and_comm_of_ne h ne hx hy).2.symm

abbrev subsetTorusElement (g : ι → Gen K) (j : ι) (s : Finset (Fin N)) : GA K N := diag fun k => if k ∈ s then (g j).ϖ else 1

omit [Fact p.Prime] [Fintype ι] in
theorem part_singleton_dia_eq (h : IsChart p g η I) (j : ι) (s : Finset (Fin N)) : part {(g j).w} (subsetTorusElement g j s) = subsetTorusElement g j s :=
  part_diag _ _ fun k => by split_ifs; exacts [(h.valid j).ϖ_at, map_one _]

variable (R) in
def sym (p : ℕ) (g : ι → Gen K) (j : ι) (m : ℕ) : End (perm R (iwQ p N g)) :=
  ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard m, hk N R (iwQ p N g) (subsetTorusElement g j s)

theorem sym_comm_diag (h : IsChart p g η I) (j j' : ι) (m : ℕ) (t : Fin N → (Af K)ˣ)
    (ht : ∀ k, part {(g j').w} (t k) = t k) : Commute (sym R p g j m) (hk N R (iwQ p N g) (diag t)) := by
  refine Commute.sum_left _ _ _ fun s _ => ?_
  rcases eq_or_ne j j' with rfl | ne
  · show _ ≫ _ = _ ≫ _
    rw [← hecke_mul_of_monomial_at_prime h j (part_diag _ _ ht) (part_singleton_dia_eq h j s) (diag_mem _ _) (diag_mem _ _),
      ← hecke_mul_of_monomial_at_prime h j (part_singleton_dia_eq h j s) (part_diag _ _ ht) (diag_mem _ _) (diag_mem _ _), ← map_mul, ← map_mul, mul_comm]
  · exact comm_of_ne h ne (part_singleton_dia_eq h j s) (part_diag _ _ ht)

theorem sym_comm_weyl (h : IsChart p g η I) (j j' : ι) (m : ℕ) (s : GA K N) (σ : Equiv.Perm (Fin N))
    (hs : s.val = σ.permMatrix _) : Commute (sym R p g j m) (hk N R (iwQ p N g) (part {(g j').w} s)) := by
  rcases eq_or_ne j j' with rfl | ne
  · show _ * _ = _ * _
    rw [sym, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_equiv σ.symm.finsetCongr (fun u => by simp [Finset.mem_powersetCard]) fun u _ => ?_
    show _ ≫ _ = _ ≫ _
    rw [← hecke_mul_of_monomial_at_prime h j (part_idem _ _) (part_singleton_dia_eq h j u) (perm_mem _ s σ hs) (diag_mem _ _),
      ← hecke_mul_of_monomial_at_prime h j (part_singleton_dia_eq h j _) (part_idem _ _) (diag_mem _ _) (perm_mem _ s σ hs)]
    congr 1
    rw [subsetTorusElement, perm_diag _ s σ hs _ fun k => by split_ifs; exacts [(h.valid j).ϖ_at, map_one _]]
    congr 2
    funext k
    simp
  · exact Commute.sum_left _ _ _ fun u _ => comm_of_ne h ne (part_singleton_dia_eq h j u) (part_idem _ _)

theorem commute_aeval {A : Type*} [Ring A] [Algebra R A] {a b : A} (c : Commute a b) (q : Polynomial R) :
    Commute a (Polynomial.aeval b q) := by
  induction q using Polynomial.induction_on' with
  | add x y hx hy => rw [map_add]; exact hx.add_right hy
  | monomial n r => rw [Polynomial.aeval_monomial]; exact Commute.mul_right (show Commute a _ from (Algebra.commutes r a).symm) (c.pow_right n)

theorem commute_sym_diagHeckeOperator (h : IsChart p g η I) (j j' : ι) (m : ℕ) (i : Fin N) {a : (Af K)ˣ} (ha : part {(g j').w} a = a) :
    Commute (sym R p g j m) (iwQDiagHeckeOperator p N R g i a) :=
  sym_comm_diag h j j' m _ fun k => by
    rw [Pi.mulSingle_apply]; split_ifs; exacts [ha, map_one _]

theorem map_sum_hom {V : Rep.{0} R (GA K N)} {α : Type} (S : Finset α) (f : α → End V) (x : V) :
    (∑ s ∈ S, f s : End V).hom x = ∑ s ∈ S, (f s).hom x :=
  map_sum (⟨⟨fun φ : End V => φ.hom x, rfl⟩, fun _ _ => rfl⟩ : End V →+ V) f S

theorem sym_gen (h : IsChart p g η I) (j : ι) (m : ℕ) {x : perm R (iwQ p N g)}
    (hx : x ∈ gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g)) :
    (sym R p g j m).hom x ∈ gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem x hx =>
    obtain ⟨u, a, ha, rfl⟩ := Set.mem_iUnion.1 hx
    rw [Rep.hom_comm_apply]
    refine Submodule.subset_span (Set.mem_iUnion.2 ⟨u, Set.mem_image_of_mem _ ?_⟩)
    rcases ha with ha | ha
    · simp only [chartRel, Set.mem_iUnion, Set.mem_range] at ha
      obtain ⟨j', i, y, rfl⟩ := ha
      refine Or.inl (Set.mem_iUnion.2 ⟨j', Set.mem_iUnion.2 ⟨i, (sym R p g j m).hom y, ?_⟩⟩)
      have c : Commute (sym R p g j m) (iwQDiagHeckeOperator p N R g i (g j').τ - 1 -
          Polynomial.aeval (iwQDiagHeckeOperator p N R g i (g j').ϖ - 1) (η j')) :=
        ((commute_sym_diagHeckeOperator h j j' m i (h.valid j').τ_at).sub_right (Commute.one_right _)).sub_right
          (commute_aeval ((commute_sym_diagHeckeOperator h j j' m i (h.valid j').ϖ_at).sub_right (Commute.one_right _)) (η j'))
      exact (DFunLike.congr_fun (congrArg (fun φ : End (perm R (iwQ p N g)) => φ.hom) c.eq) y).symm
    · simp only [weylRel, Set.mem_iUnion, Set.mem_range] at ha
      obtain ⟨j', s, ⟨σ, hs⟩, y, rfl⟩ := ha
      refine Or.inr (Set.mem_iUnion.2 ⟨j', Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨⟨σ, hs⟩, (sym R p g j m).hom y, ?_⟩⟩⟩)
      have c := (sym_comm_weyl (R := R) h j j' m s σ hs).sub_right (Commute.one_right _)
      exact (DFunLike.congr_fun (congrArg (fun φ : End (perm R (iwQ p N g)) => φ.hom) c.eq) y).symm

theorem chartT_mk (h : IsChart p g η I) (j : ι) (i : Fin N) (x : perm R (iwQ p N g)) :
    (chartT p N g η j i).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk
      (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (i + 1), (hk N R (iwQ p N g) (subsetTorusElement g j s)).hom x) := by
  let A := gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g)
  let L : (chart p N g η : Type) →ₗ[R] chart p N g η :=
    Submodule.mapQ A A (sym R p g j (i + 1)).hom.toLinearMap fun y hy => sym_gen h j (i + 1) hy
  let φ : chart p N g η ⟶ chart p N g η := Rep.ofHom ⟨L, fun u => LinearMap.ext fun q => by
    induction q using Submodule.Quotient.induction_on with
    | _ y => exact congrArg Submodule.Quotient.mk (Rep.hom_comm_apply (sym R p g j (i + 1)) u y)⟩
  have hφ : ⇑φ.hom = fun q : (chart p N g η : Type) => Submodule.Quotient.mk (p := A)
      (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (i + 1), (hk N R (iwQ p N g) (subsetTorusElement g j s)).hom q.out) := by
    funext q
    rw [← map_sum_hom]
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  have e : ∃ ψ : chart p N g η ⟶ chart p N g η, ⇑ψ.hom = fun q : (chart p N g η : Type) => Submodule.Quotient.mk (p := A)
      (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (i + 1), (hk N R (iwQ p N g) (subsetTorusElement g j s)).hom q.out) := ⟨φ, hφ⟩
  rw [show chartT p N g η j i = e.choose from dif_pos e, e.choose_spec, ← hφ, ← map_sum_hom]
  rfl

end ArtinAllFieldsProofs.SymmetricTorusOperators
