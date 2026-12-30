import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Ampleness.Density
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceAmpleness
open Matrix MatRep Function
open G (Distinct New Spec SkewPair rk)
open G.Base (InducedSubgroupH bdd_union bdd_range conj_mem_of_mem)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {κ O O' ι σ : Type} [Field κ] [Infinite κ] [CharP κ p]
  [CommRing O] [CommRing O'] {v : Marked p} {w : ι → Marked p} {z : σ → Marked p} {c : ι → ι} {b : Bool} {F T : Set (Place p)}
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {P : AnticyclotomicAxisPoint M κ}
open Module
open ArtinSoluble.Lines (primes inK)

variable (D) in
abbrev Half : Type := Fin (Rep.half D.K (ZMod p))

variable (D) in
theorem card_half : Fintype.card (Half D) = rk D.toR D.K := by
  rw [Fintype.card_fin, Rep.half, ← Subgroup.relIndex_mul_index (show D.K.toSubgroup ≤ D.E.E.toSubgroup from D.K_le_E), D.E.index_eq]
  simp [rk]

namespace AnticyclotomicAxisPoint

variable (P b w) in
abbrev CocyclesRamifiedAtLines := P.Z b (P.S ∪ primes D.K w)

instance : CA.IsCNL P.A := {}

theorem cocycles_le_cocyclesRamifiedAtLines : P.Z b P.S ≤ P.CocyclesRamifiedAtLines w b := cocycles_mono Set.subset_union_left

theorem mem_of_sz (d : Distinct D.K fun i => (w i).w) (t : ∀ i, P.PassesThroughLine₂ b (w i)) {k} (hk : k ∈ P.CocyclesRamifiedAtLines w b) (h : ∀ i, P.sz (w i) k = 0) :
    k ∈ P.Z b P.S := (lined d t).mem_cocycles_of_s hk (by simpa [sz_apply] using h)

structure IsNum (P : AnticyclotomicAxisPoint M κ) (b : Bool) (w : ι → Marked p) (L : (D.GK → ZMod p → κ) →ₗ[κ] Half D → κ) (d : Finset ι → κ) : Prop where
  ne_zero : ∀ J, d J ≠ 0 ↔ ∀ k ∈ P.CocyclesRamifiedAtLines w b, L k = 0 → (∀ i, (if i ∈ J then P.fz (w i) k else P.sz (w i) k) = 0) → k ∈ P.B b
  surj : d ∅ ≠ 0 → ∀ x (s : ι → κ), ∃ k ∈ P.CocyclesRamifiedAtLines w b, L k = x ∧ ∀ i, P.sz (w i) k = s i
  minors : d ∅ ≠ 0 → ∀ k : ι → _, (∀ i, k i ∈ P.CocyclesRamifiedAtLines w b) → (∀ i, L (k i) = 0) → (∀ a i, P.sz (w a) (k i) = if a = i then 1 else 0) →
    ∀ J, d J = d ∅ * Charts.pminor (of fun a i => P.fz (w a) (k i)) J

structure Cond (P : AnticyclotomicAxisPoint M κ) (b : Bool) where
  (L L' : Bool → (D.GK → ZMod p → κ) →ₗ[κ] Half D → κ)
  cobd : ∀ e, ∀ k ∈ P.B b, L e k = 0
  factor : ∀ e, ∃ J : Matrix (Half D) (Half D) κ, ∀ {T k}, k ∈ P.Z b T → L e k = 0 → L' (!e) k = J *ᵥ L (!e) k
  half : ∀ N ≤ P.Z b P.S, (∀ e, ∀ k ∈ N, L e k = 0) → finrank κ N + Fintype.card (Half D) ≤ finrank κ (P.Z b P.S)
  recip : ∀ {ι : Type} [Fintype ι] {w : ι → Marked p} {c}, Norm D w c → (∀ i, P.PassesThroughLine₂ b (w i)) → ∀ {h k}, h ∈ P.CocyclesRamifiedAtLines w b → k ∈ P.CocyclesRamifiedAtLines w b →
    ∀ {e}, L e h = 0 → L (!e) h ⬝ᵥ L' (!e) k = ∑ i, (P.sz (w i) h * P.fz (w (c i)) k + P.fz (w i) h * P.sz (w (c i)) k)
  num : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Marked p}, (Distinct D.K fun i => (w i).w) → (∀ i, P.PassesThroughLine₂ b (w i)) →
    ∀ e, P.IsNum b w (L e) ((M.sys e b .K).kurihara₂ P.x.tw w)

def dag : (D.GK → ZMod p → κ) →ₗ[κ] D.GK → ZMod p → κ := ⟨⟨fun k g => k (D.cK g) ∘ Neg.neg, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem dag_injective_localH1 : Injective (dag (D := D) (κ := κ)) := fun k k' e => funext₂ fun g j => by
  obtain ⟨g, rfl⟩ : ∃ x, D.cK x = g := ⟨⟨_, D.conj_mem_K (inv_mem D.c_mem_F) g.2⟩, Subtype.ext (by simp [mul_assoc])⟩
  simpa [dag] using congrFun₂ e g (-j)

variable {k : D.GK → ZMod p → κ}

theorem dag_mem_cocycles (hk : k ∈ P.Z b T) (hT : ∀ u, D.c • u ∈ T → u ∈ T) : dag k ∈ ((P.U b).tate P.A).cocycles P.A T :=
  show IsContCocycle P.A ((P.U b).tate P.A).lin (inertiaOff D.K T) (fun g => LinearMap.funLeft P.A κ Neg.neg (k (D.cK.toMonoidHom g))) from
  IsContCocycle.transport hk D.cK.toMonoidHom D.cK.continuous (by rintro _ ⟨u, hu, hx⟩; exact ⟨D.c • u, mt (hT u) hu, Place.conj_mem_I_smul.2 hx⟩)
    (LinearMap.funLeft P.A κ Neg.neg) fun g x => P.polar b g x

theorem dag_mem_trivialOn (hk : k ∈ trivialOn (P.U b).lin (pPlaces p)) : dag k ∈ trivialOn ((P.U b).tate P.A).lin (pPlaces p) := fun u hu => by
  obtain ⟨x, hx⟩ := hk (D.c • u) (by simpa using hu)
  refine ⟨x ∘ Neg.neg, fun g (hg : (g : 𝔾 p) • u = u) => ?_⟩
  exact (congrArg (· ∘ Neg.neg) (hx (D.cK g) (by simp only [Subgroup.smul_def, D.coe_conj_complexConjugation, mul_smul, inv_smul_smul, hg]))).trans
    (congrArg (· - x ∘ Neg.neg) (P.polar b g x))

omit [DecidableEq ι] in
theorem fz_dag_and_sz_dag (n : Norm D w c) (t : ∀ i, P.PassesThroughLine₂ b (w i)) (hk : k ∈ P.Z b T) (i) :
    P.fz (w i) (dag k) = P.fz (w (c i)) k ∧ P.sz (w i) (dag k) = -P.sz (w (c i)) k := by
  obtain ⟨g, hg, e⟩ := n.norm i
  lift g to D.GK using D.N_le_K hg
  have u := P.U_N b hg
  have e1 : g * D.cK (fr D (w i)) = fr D (w (c i)) * g := Subtype.ext (by
    simp only [Subgroup.coe_mul, D.coe_conj_complexConjugation, coe_fr (t _).deep]; exact mul_inv_eq_iff_eq_mul.1 (congrArg Marked.φ e))
  have e2 : inK D.K (w (c i)).τ * (g * D.cK (inK D.K (w i).τ)) = g := Subtype.ext (by
    simp only [Subgroup.coe_mul, D.coe_conj_complexConjugation, Bundle.coe_τ (t _).deep]
    rw [← show g * (D.c * (w i).τ⁻¹ * D.c⁻¹) * g.1⁻¹ = (w (c i)).τ from congrArg Marked.τ e]; group)
  have j := (t i).idx_c (t (c i)) (by simpa [u] using congrArg (P.U b) e1.symm)
  replace e1 := congrArg (k · (P.idx (w (c i)))) e1
  replace e2 := congrArg (k · (P.idx (w (c i)))) e2
  simp only [cocycle_mul hk, u, (t _).U_τ, one_mulVec, Pi.add_apply, (t _).row] at e1 e2
  simp only [fz_apply, sz_apply, dag, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, ← j]
  exact ⟨by linear_combination e1, by linear_combination e2⟩

open Rep in
theorem isNum (d : Distinct D.K fun i => (w i).w) (t : ∀ i, P.PassesThroughLine₂ b (w i)) {e : Half D → Chain D.K κ (ZMod p)}
    (he : ∀ i, e i ∈ Rep.cycles (K := D.K) (P.U b)) (N : LModel (K := D.K) P.A (P.U b) P.S w) {u : κ} (hu : u ≠ 0) :
    P.IsNum b w (.pi fun i => Point.ev (e i)) fun J => u * N.num w (P.rows w) e J := by
  have det := (P.totReg b).isDet N
  have cl := Point.rows_closed (P.isRep b) (lined d t).new (lined d t).line he
  have r1 (J : Finset ι) (i) : Point.rows w (P.rows w) e J (.inl i) = e i := rfl
  have r2 (J : Finset ι) (i k) : Point.ev (Point.rows w (P.rows w) e J (.inr i)) k = if i ∈ J then P.fz (w i) k else P.sz (w i) k := by
    by_cases h : i ∈ J <;> simp [Point.rows, h, fz_apply, sz_apply]
  simp only [Point.num_eq]
  refine ⟨fun J => ?_, fun h x s => ?_, fun h k k1 k2 k3 J => ?_⟩
  · rw [mul_ne_zero_iff_left hu, det.ne_zero_iff _ (cl J)]
    simp only [Sum.forall, r1, r2, and_imp, funext_iff (g := (0 : Half D → κ))]; rfl
  · obtain ⟨k, hk, h⟩ := det.surj _ (right_ne_zero_of_mul h) (Sum.elim x s)
    exact ⟨k, hk, funext fun i => h (.inl i), fun i => by simpa [r2] using h (.inr i)⟩
  choose a a1 a2 using fun j => det.surj _ (right_ne_zero_of_mul h) (Pi.single (.inl j) 1)
  have key (J : Finset ι) : (of fun i j => Point.ev (Point.rows w (P.rows w) e J i) (Sum.elim a k j)).det =
      Charts.pminor (of fun a i => P.fz (w a) (k i)) J := by
    have (A : Matrix (Half D ⊕ ι) (Half D ⊕ ι) κ) (h0 : A.toBlocks₁₂ = 0) (h1 : A.toBlocks₁₁ = 1) : A.det = A.toBlocks₂₂.det := by
      conv_lhs => rw [← fromBlocks_toBlocks A, h0, det_fromBlocks_zero₁₂, h1, det_one, one_mul]
    rw [this _ (by exact Matrix.ext fun i j => congrFun (k2 j) i)
      (by exact Matrix.ext fun i j => (a2 j (.inl i)).trans (by simp [one_apply, Pi.single_apply])),
      twoBlockTriangular_det _ (· ∈ J) fun i hi j hj => by simp [toBlocks₂₂, r2, k3, hi, (ne_of_mem_of_not_mem hj hi).symm]]
    refine (congrArg₂ (· * ·) ?_ ((congrArg Matrix.det ?_).trans det_one)).trans (mul_one _)
    · unfold Charts.pminor; congr! 1; ext i j; simp [toBlocks₂₂, r2, toSquareBlockProp]
    · ext i j; simp [toBlocks₂₂, r2, toSquareBlockProp, i.2, k3, one_apply, Subtype.ext_iff]
  have := det.cross (Sum.elim a k) (Sum.rec a1 k1) _ _ (cl J) (cl ∅)
  rw [key, key] at this
  rw [mul_assoc, ← this]; simp [Charts.pminor]

theorem indep_comp {ρ : MatRep D.GK (ZMod p) κ} {e : ι → _} (h : Rep.Indep (K := D.K) P.A ρ e) (f : σ ≃ ι) : Rep.Indep (K := D.K) P.A ρ (e ∘ f) :=
  let ⟨u, h1, h2, h3⟩ := h
  ⟨u ∘ f, fun _ => h1 _, fun _ _ => h2 _ _, fun i => (h3 (f i)).imp fun _ k => ⟨k.1, fun j a => (k.2 _ a).trans (by simp)⟩⟩

open Rep in
theorem nonempty_cond (tr : M.IsTrue) (P : AnticyclotomicAxisPoint M κ) (b) : Nonempty (P.Cond b) := by
  have reg := P.totReg b
  obtain ⟨e, (he : Indep (K := D.K) P.A (P.U b) e), num⟩ := @tr κ _ P.x b P.alg P.alg_mapCoeff P.anti P.near P.tame reg
  have f : Fin (2 * Rep.half D.K (ZMod p)) ≃ Bool × Half D := Fintype.equivOfCardEq (by simp)
  obtain ⟨e', ⟨u, hu, -⟩, recip⟩ := reg.recip (indep_comp he f)
  obtain ⟨e', rfl⟩ := f.injective.surjective_comp_right e'
  replace hu := fun i => hu (f.symm i)
  simp only [Function.comp_apply, f.apply_symm_apply, fun h k => f.sum_comp fun i => Point.ev (e i) h * Point.ev (e' i) k] at hu recip
  have triv {T k} (hk : k ∈ P.Z b T) (h : ∀ i, Point.ev (e i) k = 0) :=
    dag_mem_trivialOn (P := P) (b := b) ((indep_comp he f).trivialOn ⟨D.p_ne_two, D.K_complex, P.level, P.tame⟩ (P.isRep b)
      (Regular.hasNoResidualInvariants_of_regular ⟨D.p_ne_two, D.K_complex, P.level, P.tame, P.isRep b,
        eq_top_mono (Submodule.span_mono (Set.range_comp_subset_range Subtype.val _)) (P.span_U b), reg.inv⟩) (E := κ) hk
      fun i => (Point.ev_apply (e (f i)) k).symm.trans (h _))
  refine ⟨fun t => .pi fun i => Point.ev (e (t, i)), fun t => .pi fun i => -Point.ev (e' (t, i)) ∘ₗ dag,
    fun t k h => funext fun i => Point.ev_eq_zero (Point.cycles_le_closed (Point.mem_cycles_of_indep he _)) h, fun t => ?_, fun N le h => ?_,
    fun {ι} _ w c n t h k hh hk s h0 => ?_, fun {ι} _ _ w d t s => ?_⟩
  · choose J hJ using fun i => (Submodule.mem_span_range_iff_exists_fun κ).1 <| mem_span_of_iInf_ker_le_ker
      (L := fun j => (Point.ev (e j)).domRestrict (P.Z b .univ)) (K := (-Point.ev (e' i) ∘ₗ dag).domRestrict _) fun k h => by
        obtain ⟨x, hx⟩ := triv k.2 ((Submodule.mem_iInf _).1 h) _ (hu i).1
        refine neg_eq_zero.2 (.trans ?_ (Point.mem_closed.1 (Point.mem_closed'.2 (hu i).2.zero) x))
        rw [LinearMap.comp_apply, Point.ev_apply, Point.ev_apply]
        exact Finsupp.sum_congr fun g hg => congrArg _ (hx g (Place.mem_D.1 ((hu i).2.mem g hg)))
    refine ⟨of fun i j => J (!t, i) (!t, j), fun {T k} hk h => funext fun i => ?_⟩
    replace h (j : Half D) : Point.ev (e (t, j)) k = 0 := congrFun h j
    refine (LinearMap.congr_fun (hJ (!t, i)) ⟨k, cocycles_mono T.subset_univ hk⟩).symm.trans ?_
    cases t <;> simp [Fintype.sum_prod_type, h, mulVec, dotProduct]
  · have l := lined (P := P) (b := b) (w := Empty.elim) nofun nofun
    have := reg.finrank_cocycles l.new l.line
    rw [show P.S ∪ primes D.K (Empty.elim : _ → Marked p) = P.S by simp] at this
    refine le_trans (add_le_add (le_add_right ?_) (Fintype.card_fin _).le) this.ge
    have : FiniteDimensional κ (((P.U b).tate P.A).selmerCocyclesTrivialOn P.A P.S P.S) := Bundle.finiteDim D.K_le_E P.level reg.tate.rep inf_le_left
    refine (N.equivMapOfInjective dag dag_injective_localH1).finrank_eq.le.trans (Submodule.finrank_mono ?_)
    rintro _ ⟨k, hk, rfl⟩
    have m := dag_mem_cocycles (le hk) (P.x.T.cStable.mem_of_c_smul P.level.stable)
    exact ⟨m, fun v hv => (em _).elim (triv (le hk) (fun i => congrFun (h i.1 k hk) i.2) v) fun n => reg.tate.trivial m v ⟨hv, n⟩⟩
  · have st : D.CStable (P.S ∪ primes D.K w) := fun v => Or.imp (P.x.T.cStable v) fun a => by
      obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 a
      obtain ⟨x, hx, e⟩ := n.norm i
      refine Set.mem_iUnion.2 ⟨c i, _, mul_mem (D.conj_mem_K D.c_mem_F hg) (inv_mem (D.N_le_K hx)), ?_⟩
      simp [← show x • D.c • (w i).w = (w (c i)).w from congrArg Marked.w e, mul_smul]
    have m := dag_mem_cocycles hk (st.mem_of_c_smul (Bundle.level P.level w).stable)
    replace h0 (j : Half D) : Point.ev (e (s, j)) h = 0 := congrFun h0 j
    refine .trans ?_ ((neg_eq_of_add_eq_zero_right (recip ι w (lined n.distinct t).new h hh _ m)).trans (Finset.sum_congr rfl fun i _ => ?_))
    · cases s <;> simp [Fintype.sum_prod_type, h0, dotProduct]
    have := Point.pair_line' (P.isRep b) P.level.2 (t i).deep (fun x hx => D.K_fixed x ((t i).deep.moving.toAbsoluteGalois_eq_one_of_mem_inertia hx)) (t i).notMem
      (t i).spec.2.2 (t i).spec.2.1 ((algebraMap X.Λbar _).comp (algebraMap _ _)) hh m
    have sf := fz_dag_and_sz_dag n t hk i
    simp only [fz_apply, sz_apply] at sf ⊢
    simpa [(t i).tame, ArtinSoluble.D.Cond.atLine, sf] using this
  · obtain ⟨N, u, hu, h⟩ := num s ι w (P.rows w) (through d t s) (lined d t).line
    rw [funext h]; exact isNum d t (fun _ => Point.mem_cycles_of_indep he _) N hu

end AnticyclotomicAxisPoint
end ArtinSoluble.L.SliceTheory.SliceAmpleness
