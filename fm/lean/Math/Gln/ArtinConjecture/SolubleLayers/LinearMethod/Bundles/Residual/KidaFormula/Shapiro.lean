import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenShapiro
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Shapiro
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.KidaFormula
open Function Matrix Lines
variable {p : ℕ} [Fact p.Prime] {ι ν α β γ G A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R] [CommGroup G] [Fintype G] [DecidableEq G]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

def reg : MonoidAlgebra R G →ₐ[R] Matrix G G R := MonoidAlgebra.lift R _ G
  { toFun s := of fun g h => if g * s = h then 1 else 0
    map_one' := by ext; simp [one_apply]
    map_mul' a b := by ext; simp [Matrix.mul_apply, -mul_ite, mul_assoc] }

theorem reg_single (s g h : G) (r : R) : reg (.single s r) g h = if g * s = h then r else 0 := by simp [reg]

theorem reg_apply (x : MonoidAlgebra R G) (g h) : reg x g h = x.coeff (g⁻¹ * h) := by
  induction x using MonoidAlgebra.induction_linear <;> simp [*, reg_single, Finsupp.single_apply, eq_inv_mul_iff_mul_eq]

theorem reg_injective : Injective (reg (R := R) (G := G)) := fun a b e => by ext g; simpa [reg_apply] using congrFun₂ e 1 g

def ex (M : Matrix α β (MonoidAlgebra R G)) : Matrix (α × G) (β × G) R := of fun a b => reg (M a.1 b.1) a.2 b.2

theorem ex_mul [Fintype β] (M : Matrix α β (MonoidAlgebra R G)) (N : Matrix β γ (MonoidAlgebra R G)) : ex (M * N) = ex M * ex N := by
  ext; simp [ex, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

abbrev dist : α × G ⊕ β × G ≃ (α ⊕ β) × G := (Equiv.sumProdDistrib α β G).symm

def exVec (M : GalMat (MonoidAlgebra R G) ι) (a : ι × G → ι × G ⊕ ι × G) : R :=
  (fromRows ((ex M.B).submatrix id dist) (((ex M.C).submatrix dist dist).submatrix a id)).det

theorem exVec_map (M : GalMat (MonoidAlgebra R G) ι) (f : R →+* R') (a) : exVec (M.map (MonoidAlgebra.mapRingHom G f)) a = f (exVec M a) := by
  have : ∀ x g h, reg (MonoidAlgebra.mapRingHom G f x) g h = f (reg x g h) := by simp [reg_apply]
  rw [exVec, exVec, RingHom.map_det]; congr 1; ext (i | i) j <;> exact this _ _ _

variable {K L : LimitField p} {ρ : MatRep K.toSubgroup ν R} {ρ' : MatRep K.toSubgroup ν (MonoidAlgebra R G)} {S Z : Set (Place p)}
  {q : K.toSubgroup →* G} {s : G → K.toSubgroup}

variable (L ρ ρ' S Z q s) in
structure Taut : Prop where
  le : L.toSubgroup ≤ K
  ker : ∀ k, q k = 1 ↔ k.1 ∈ L
  sec : ∀ g, q (s g) = g
  rep : ∀ k i j, ρ' k i j = .single (q k) (ρ k i j)
  stS : IsStable K S
  stZ : IsStable K Z
  unr : UnramOutside K L S

namespace Taut
variable (h : Taut L ρ ρ' S Z q s)
include h

section
variable {N : Type} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N] [Module (MonoidAlgebra R G) (G → N)]
  [IsScalarTower A (MonoidAlgebra R G) (G → N)] (sm : ∀ (x : MonoidAlgebra R G) (n : G → N), x • n = mvec (reg x) n)
include sm

theorem act (k) (x : ν → G → N) (i g) : ρ'.tensor (G → N) k x i g = mvec (ρ k) (x · (g * q k)) i := by
  show mvec (ρ' k) x i g = _
  simp [mvec, sm, h.rep, reg_single]

theorem equiv {b} (hb : b ∈ ρ'.H1 A S Z (G → N)) (k : K.toSubgroup) (z g) : (b (k • z) · g) = mvec (ρ k) (b z · (g * q k)) :=
  funext fun i => (congrFun₂ (IsSymbol.equiv hb k z.1 z.2) i g).trans (h.act sm k _ i g)

theorem bijOn : Set.BijOn (fun (b : Place p × Place p → ν → G → N) z i => b z i 1) (ρ'.H1 A S Z (G → N)) ((ρ.res h.le).H1 A S Z N) := by
  refine ⟨fun b (hb : IsSymbol _ _ _ _ b) => ⟨fun z z' n => ?_, fun z a z' a' z'' a'' => ?_, fun k z z' => ?_, fun z a g m => ?_, fun z a => ?_⟩,
    fun b hb c hc e => funext₃ fun z i g => ?_, fun b (hb : IsSymbol _ _ _ _ b) => ?_⟩
  · exact funext fun i => congrFun₂ (hb.zero z z' n) i 1
  · exact funext fun i => congrFun₂ (hb.add z a z' a' z'' a'') i 1
  · exact (h.equiv sm hb ⟨k, h.le k.2⟩ (z, z') 1).trans (by rw [(h.ker ⟨k, h.le k.2⟩).2 k.2, mul_one]; rfl)
  · exact funext fun i => congrFun₂ (hb.unr z a ⟨g, h.le g.2⟩ m) i 1
  · exact .pi fun i => (((hb.cont z a).comp (continuous_inclusion h.le)).apply i).apply 1
  · have k := fun b (hb : b ∈ ρ'.H1 A S Z (G → N)) => congrFun (h.equiv sm hb (s g)⁻¹ (s g • z) g) i
    simp only [inv_smul_smul, map_inv q, h.sec, mul_inv_cancel] at k
    rw [k b hb, k c hc]; exact congrArg (mvec _ · i) (congrFun e _)
  have wd : ∀ k k' z, q k = q k' → mvec (ρ k⁻¹) (b (k • z)) = mvec (ρ k'⁻¹) (b (k' • z)) := fun k k' z e => by
    obtain ⟨l, rfl⟩ : ∃ l, l * k' = k := mul_right_surjective k' k
    rw [mul_smul, show b (l • k' • z) = mvec (ρ l) (b (k' • z)) from hb.equiv ⟨l, (h.ker l).1 (by simpa using e)⟩ _ _, ← matVec_mul, ← _root_.map_mul]
    simp only [_root_.mul_inv_rev, inv_mul_cancel_right]
  have hz : ∀ (k : K.toSubgroup) z, k • z ∈ Z ↔ z ∈ Z := fun k z => h.stZ.smul_mem_iff k.2
  refine ⟨fun z i g => mvec (ρ (s g)⁻¹) (b (s g • z)) i, ⟨fun z z' n => funext₂ fun i g => ?_, fun z a z' a' z'' a'' => funext₂ fun i g => ?_,
    fun k z z' => funext₂ fun i g => ?_, fun z a k m => funext₂ fun i g => ?_, fun z a => .pi fun i => .pi fun g => ?_⟩,
    funext fun z => (wd (s 1) 1 z (by simp [h.sec])).trans (by simp)⟩
  · simp [mvec, hb.zero (s g • z) (s g • z') (by rwa [hz, hz])]
  · simp [mvec, ← hb.add _ ((hz (s g) _).2 a) _ ((hz (s g) _).2 a') _ ((hz (s g) _).2 a''), Finset.sum_add_distrib]
  · refine Eq.trans ?_ (h.act sm k _ i g).symm
    show _ = mvec (ρ k) (mvec _ _) i
    rw [wd (s (g * q k)) (s g * k) _ (by simp [h.sec]), ← matVec_mul, ← _root_.map_mul, _root_.mul_inv_rev, mul_inv_cancel_left, mul_smul]; rfl
  · obtain ⟨l, hl, e⟩ := Selmer.conj_inertia h.stS h.unr m (s g)⁻¹.2
    have : b (s g • z, s g • k • z) = 0 := by simpa [Subgroup.smul_def, e, mul_smul] using hb.unr _ ((hz (s g) _).2 a) l hl
    simp [mvec, this]
  · have ht : IsCosetReps K.toSubgroup L fun g => (s g).1 :=
      { le := h.le, mem := fun g => (s g).2
        surj := fun k m => ⟨q ⟨k, m⟩, (h.ker ((s _)⁻¹ * ⟨k, m⟩)).1 (by simp [h.sec])⟩
        inj := fun a b m => by simpa [h.sec, inv_mul_eq_one] using (h.ker ((s a)⁻¹ * s b)).2 m }
    have := (Selmer.isCont_glue (A := A) ht (fun k => b (s g • z, k • z)) fun k hk =>
      ((IsCont.const (b (s g • z, k • z))).add (hb.cont _ (h.stZ k hk z a))).congr fun l => by
        rw [mul_smul]; exact hb.add _ ((hz _ _).2 a) _ (h.stZ k hk z a) _ (h.stZ _ (h.le l.2) _ (h.stZ k hk z a))).comp
      (f := fun k => s g * k) (by fun_prop)
    exact (IsCont.sum .univ fun j _ => (IsCont.const (ρ (s g)⁻¹ i j)).smul (this.apply j)).congr fun k => by simp [mvec, Subgroup.smul_def, mul_smul]

theorem coord (gal : IsGaloisExt K.toSubgroup L) {b} (hb : b ∈ ρ'.H1 A S Z (G → N)) {z} (hz : z ∈ Z) {x} (m : x ∈ L) {ℓ} (fix : ℓ ᵥ* ρ (inK K x) = ℓ) (g) :
    dot (algebraMap R (MonoidAlgebra R G) ∘ ℓ) (b (z, inK K.toSubgroup x • z)) g =
      dot (ℓ ᵥ* ρ (s g)⁻¹) (b (z, inK L.toSubgroup ((s g).1 * x * (s g).1⁻¹) • z) · 1) := by
  lift x to K.toSubgroup using h.le m
  rw [show inK K.toSubgroup x.1 = x from dif_pos x.2] at fix ⊢
  have d : ∀ (ℓ : ν → R) (k : K.toSubgroup) z g, dot ℓ (b (k • z) · g) = dot (ℓ ᵥ* ρ k) (b z · (g * q k)) := fun ℓ k z g => by
    rw [h.equiv sm hb]
    simp [dot, Fintype.linearCombination_apply, mvec, vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, mul_smul]; exact Finset.sum_comm
  rw [show (z, inK L.toSubgroup ((s g).1 * x * (s g).1⁻¹) • z) = s g • ((s g)⁻¹ • z, x • (s g)⁻¹ • z) by
    rw [inK, dif_pos (gal.conj_mem _ (s g).2 _ m)]; simp [Subgroup.smul_def, mul_smul],
    d, vecMul_vecMul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, vecMul_one, one_mul, h.sec]
  have st : ∀ (k : K.toSubgroup) {z}, z ∈ Z → k • z ∈ Z := fun k _ => h.stZ k k.2 _
  have hy := st (s g)⁻¹ hz
  generalize (s g)⁻¹ • z = y at hy
  have e := d ℓ x (z, y) g
  rw [fix, (h.ker x).2 m, mul_one] at e
  have := congrArg (fun v : ν → G → N => dot ℓ (v · g)) ((IsSymbol.add hb z hz _ (st x hz) _ (st x hy)).trans (IsSymbol.add hb z hz y hy _ (st x hy)).symm)
  simp [dot, Fintype.linearCombination_apply, Finset.sum_add_distrib] at e this
  rw [e, add_comm, add_right_inj] at this
  simpa [dot, Fintype.linearCombination_apply, sm, mvec, reg_single] using this
end

theorem hasModel {Q : ι → Marked p} {ℓ Q' ℓ'} (ab : GreenShapiro.Above ρ L Q ℓ Q' ℓ' Prod.fst fun z : ι × G => s z.2) {z} (hz : z ∈ Z)
    [Fintype β] {B : Matrix α β _} {C} (H : HasModel A ρ' S Z Q (fun i => algebraMap R _ ∘ ℓ i) z B C) :
    HasModel A (ρ.res h.le) S Z Q' ℓ' z (ex B) ((ex C).submatrix dist id) := by
  obtain ⟨u, P, co⟩ := H
  refine ⟨fun t => (ex (u t)).submatrix (·, 1) id, ?_⟩
  simp only [Presents, ← forall_and]
  intro N _ _ _ _
  obtain ⟨_, sm⟩ : ∃ _ : Module (MonoidAlgebra R G) (G → N), ∀ (x : MonoidAlgebra R G) (n : G → N), x • n = mvec (reg x) n :=
    open Matrix.Module in ⟨.compHom (G → N) (reg (R := R) (G := G)).toRingHom, fun _ _ => rfl⟩
  have : IsScalarTower A (MonoidAlgebra R G) (G → N) := .of_algebraMap_smul fun a n => by rw [sm]; ext; simp [mvec, reg_single]
  have mv : ∀ {γ : Type} (M : Matrix γ β (MonoidAlgebra R G)) (x : β × G → N) i g, mvec M (curry x) i g = mvec (ex M) x (i, g) := by
    simp [mvec, sm, ex, Fintype.sum_prod_type]
  have ker : ∀ x : β × G → N, mvec B (curry x) = 0 ↔ mvec (ex B) x = 0 := by simp [funext_iff, mv]
  have eu : ∀ x : β × G → N, (fun t i => mvec (u t) (curry x) i 1) = fun t => mvec ((ex (u t)).submatrix (·, 1) id) x := fun x => funext₂ fun t i => mv _ x i 1
  refine ⟨(((h.bijOn sm).comp (P (G → N))).comp ((Equiv.curry β G N).bijOn ker)).congr fun x _ => eu x, fun x e => ?_⟩
  have hb := (P (G → N)).mapsTo ((ker x).2 e)
  have co := fun k g => (mv C x k g).symm.trans (congrFun₂ (co (G → N) _ ((ker x).2 e)) k g)
  rw [← eu]
  ext (⟨i, g⟩ | ⟨i, g⟩) <;> simp only [coords, Sum.elim_inl, Sum.elim_inr, ab.Q_eq, ab.ℓ_eq]
  · exact (co (.inl i) g).trans (h.coord sm ab.gal hb hz (ab.τ_mem i) (ab.τ_fix i) g)
  · exact (co (.inr i) g).trans (h.coord sm ab.gal hb hz (ab.φ_mem i) (ab.φ_fix i) g)

end ArtinSoluble.L.LagrangianBundles.Tr.KidaFormula.Taut
