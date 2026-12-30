import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductOnePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section pure
variable {R : Type} [CommRing R] {n : ℕ}

theorem diagonalGL_fun_one₂ : (dg (fun _ => 1) : GL (Fin n) R) = 1 := by
  apply Units.ext; simp [dg]

theorem inv_diagonal_eq_diagonal_pi_inv (hm : MatApi R n) (t : Fin n → Rˣ) : (dg t)⁻¹ = dg (t⁻¹) := by
  rw [inv_eq_iff_mul_eq_one, ← hm.dg.1, mul_inv_cancel]; exact diagonalGL_fun_one₂

theorem uni_one (hm : MatApi R n) : Uni (1 : GL (Fin n) R) := ((hm.z0 1).2.1).2 (hm.zs 0).1
theorem uni_mul (hm : MatApi R n) {a b : GL (Fin n) R} (ha : Uni a) (hb : Uni b) : Uni (a * b) :=
  ((hm.z0 _).2.1).2 ((hm.zs 0).2.1 a b (((hm.z0 a).2.1).1 ha) (((hm.z0 b).2.1).1 hb))
theorem uni_inv (hm : MatApi R n) {a : GL (Fin n) R} (ha : Uni a) : Uni a⁻¹ :=
  ((hm.z0 _).2.1).2 ((hm.zs 0).2.2 a (((hm.z0 a).2.1).1 ha))
theorem unipotent_diagonal_inv_conj (hm : MatApi R n) (t : Fin n → Rˣ) {a : GL (Fin n) R} (ha : Uni a) : Uni ((dg t)⁻¹ * a * dg t) :=
  ((hm.z0 _).2.1).2 (hm.dg.2.2.2 0 t a (((hm.z0 a).2.1).1 ha))
theorem uni_cj' (hm : MatApi R n) (t : Fin n → Rˣ) {a : GL (Fin n) R} (ha : Uni a) : Uni (dg t * a * (dg t)⁻¹) := by
  have := unipotent_diagonal_inv_conj hm t⁻¹ ha
  rwa [← inv_diagonal_eq_diagonal_pi_inv hm, inv_inv] at this

def IwasawaCell (K : Subgroup (GL (Fin n) R)) (t : Fin n → Rˣ) : Set (GL (Fin n) R) :=
  {g | ∃ y x, Uni y ∧ x ∈ K ∧ g = y * dg t * x}

theorem unipotent_mul_mem_cell_iff (hm : MatApi R n) (K : Subgroup (GL (Fin n) R)) (t : Fin n → Rˣ) {y : GL (Fin n) R} (hy : Uni y) (g : GL (Fin n) R) :
    y * g ∈ IwasawaCell K t ↔ g ∈ IwasawaCell K t := by
  constructor
  · rintro ⟨y', x, hy', hx, e⟩
    refine ⟨y⁻¹ * y', x, uni_mul hm (uni_inv hm hy) hy', hx, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_assoc y', ← e]; group
  · rintro ⟨y', x, hy', hx, rfl⟩
    exact ⟨y * y', x, uni_mul hm hy hy', hx, by group⟩

theorem diagonal_mul_mem_cell_iff (hm : MatApi R n) (K : Subgroup (GL (Fin n) R)) (t : Fin n → Rˣ) (g : GL (Fin n) R) :
    dg t * g ∈ IwasawaCell K t ↔ g ∈ IwasawaCell K (fun _ => 1) := by
  constructor
  · rintro ⟨y, x, hy, hx, e⟩
    refine ⟨(dg t)⁻¹ * y * dg t, x, unipotent_diagonal_inv_conj hm t hy, hx, ?_⟩
    rw [diagonalGL_fun_one₂, mul_one, mul_assoc, mul_assoc, ← mul_assoc y, ← e]; group
  · rintro ⟨y, x, hy, hx, rfl⟩
    refine ⟨dg t * y * (dg t)⁻¹, x, uni_cj' hm t hy, hx, ?_⟩
    rw [diagonalGL_fun_one₂]; group

theorem mem_cell_one_iff₂ (hm : MatApi R n) (K : Subgroup (GL (Fin n) R)) (g : GL (Fin n) R) :
    g ∈ IwasawaCell K (fun _ => 1) ↔ ∃ y, Uni y ∧ y * g ∈ K := by
  constructor
  · rintro ⟨y, x, hy, hx, rfl⟩
    refine ⟨y⁻¹, uni_inv hm hy, ?_⟩
    rw [diagonalGL_fun_one₂]; simpa using hx
  · rintro ⟨y, hy, h⟩
    refine ⟨y⁻¹, y * g, uni_inv hm hy, h, ?_⟩
    rw [diagonalGL_fun_one₂]; group

theorem isOpen_cell₂ [TopologicalSpace R] [IsTopologicalRing R] (K : Subgroup (GL (Fin n) R)) (hK : IsOpen (K : Set (GL (Fin n) R)))
    (t : Fin n → Rˣ) : IsOpen (IwasawaCell K t) := by
  rw [isOpen_iff_forall_mem_open]
  rintro g ⟨y, x, hy, hx, e⟩
  refine ⟨(fun z => g⁻¹ * z) ⁻¹' K, ?_, hK.preimage (continuous_const.mul continuous_id), ?_⟩
  · intro z hz
    refine ⟨y, x * (g⁻¹ * z), hy, K.mul_mem hx hz, ?_⟩
    rw [← mul_assoc, ← e]; group
  · simp
end pure

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem isOpen_integralGL_adicCompletion₂ (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (v : Pl k) : IsOpen (KO v n : Set (GL (Fin n) (v.adicCompletion k))) := by
  have h1 : IsOpen {x : v.adicCompletion k | ‖x‖ ≤ 1} := by
    have : {x : v.adicCompletion k | ‖x‖ ≤ 1} = (v.adicCompletionIntegers k : Set (v.adicCompletion k)) := by
      ext x; exact (hb.nrm v x).1
    rw [this]; exact Valued.isOpen_valuationSubring _
  have : (KO v n : Set (GL (Fin n) (v.adicCompletion k))) =
      ⋂ a, ⋂ b, ((fun y : GL (Fin n) (v.adicCompletion k) => y.val a b) ⁻¹' {x | ‖x‖ ≤ 1} ∩
        (fun y : GL (Fin n) (v.adicCompletion k) => y.inv a b) ⁻¹' {x | ‖x‖ ≤ 1}) := by
    ext y; simp only [SetLike.mem_coe, hc.ko v y, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [this]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => IsOpen.inter ?_ ?_
  · exact h1.preimage ((Units.continuous_val (M := Matrix (Fin n) (Fin n) (v.adicCompletion k))).matrix_elem a b)
  · exact h1.preimage ((Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) (v.adicCompletion k))).matrix_elem a b)

def wt (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (l : Fin n → ℤ) : Fin n → (v.adicCompletion k)ˣ := fun j => ϖ ^ l j

def P (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (l : Fin n → ℤ) : Set (G k n) := {g | gv v g ∈ IwasawaCell (KO v n) (wt v ϖ l)}

theorem P_open (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (l : Fin n → ℤ) : IsOpen (P v ϖ l) :=
  (isOpen_cell₂ _ (isOpen_integralGL_adicCompletion₂ hb hc v) _).preimage (hc.cont.2.2 v)

theorem P_uniq (hi : LocalIwasawaDecomposition₃) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (g : G k n) : ∃! l, g ∈ P v ϖ l :=
  hi k v n ϖ hϖ (gv v g)

theorem P_disj (hi : LocalIwasawaDecomposition₃) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) :
    Pairwise (Function.onFun Disjoint (P (n := n) v ϖ)) := by
  intro l l' hne
  rw [Function.onFun, Set.disjoint_left]
  intro g h h'
  exact hne ((P_uniq hi v ϖ hϖ g).unique h h')

theorem P_union (hi : LocalIwasawaDecomposition₃) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) : ⋃ l, P (n := n) v ϖ l = Set.univ := by
  ext g; simpa using (P_uniq hi v ϖ hϖ g).exists

theorem P_clopen (hi : LocalIwasawaDecomposition₃) (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ)
    (l : Fin n → ℤ) : IsClopen (P v ϖ l) := by
  refine ⟨?_, P_open hb hc v ϖ l⟩
  have : (P v ϖ l)ᶜ = ⋃ l' : {l' // l' ≠ l}, P v ϖ l'.1 := by
    ext g
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists, exists_prop]
    constructor
    · intro h
      obtain ⟨l', h', -⟩ := P_uniq hi v ϖ hϖ g
      exact ⟨l', fun e => h (e ▸ h'), h'⟩
    · rintro ⟨l', hne, h'⟩ h
      exact hne ((P_uniq hi v ϖ hϖ g).unique h' h)
  rw [← isOpen_compl_iff, this]
  exact isOpen_iUnion fun l' => P_open hb hc v ϖ l'.1

theorem P_zero (hm : St_mat) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) : P (n := n) v ϖ 0 = {g | NK v g} := by
  ext g
  have : wt (n := n) v ϖ 0 = fun _ => 1 := by funext j; simp [wt]
  simp only [P, this, Set.mem_ofPred_eq, mem_cell_one_iff₂ (hm _ n), NK]

theorem P_shift (hm : St_mat) (hc : AdelicGLComponentProperties k n) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (l : Fin n → ℤ) (g : G k n) :
    finitePlaceEmbedding v (dg (wt v ϖ l)) * g ∈ P v ϖ l ↔ NK v g := by
  have h0 : NK v g ↔ g ∈ P v ϖ 0 := by rw [P_zero hm]; rfl
  have : wt (n := n) v ϖ 0 = fun _ => 1 := by funext j; simp [wt]
  rw [h0]
  simp only [P, Set.mem_ofPred_eq, map_mul, (hc.jF v _).2.1, diagonal_mul_mem_cell_iff (hm _ n), this]

theorem P_left (hm : St_mat) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (l : Fin n → ℤ) (y g : G k n) (hy : IsUnipotentTrivialColumns₂ 0 y) :
    y * g ∈ P v ϖ l ↔ g ∈ P v ϖ l := by
  have : Uni (gv v y) := ((hm _ n).z0 _).2.1.2 ((((hm _ n).map _ (pv v)).2.2.2 y).2.2.2 0 hy)
  simp only [P, Set.mem_ofPred_eq, map_mul, unipotent_mul_mem_cell_iff (hm _ n) _ _ this]

end GeneralLinearForms.Proofs₂.EulerProductOnePlace
