import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.SubfieldCoordinates
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.ContinuousExtension
set_option autoImplicit false

noncomputable section
open Matrix NumberField IsDedekindDomain Topology
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open ArtinGalois.Z (FiniteAdeles₈)
open scoped Classical
namespace ArtinAllFieldsLemmas.AdelicLinearHomeomorphism
variable {k K n : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Fintype n] [DecidableEq n] {N : ℕ}

theorem exists_up : ∃ f : FiniteAdeles₈ k →+ FiniteAdeles₈ K, Continuous f ∧ ∀ x : k, f (algebraMap k _ x) = algebraMap K _ (algebraMap k K x) := by
  obtain ⟨F, hc, hF⟩ := exists_ext (a := Unit) (b := Unit) ((algebraMap k K).toAddMonoidHom.compLeft Unit)
  refine ⟨(Pi.evalAddMonoidHom (fun _ : Unit => FiniteAdeles₈ K) ()).comp (F.comp (AddMonoidHom.mk' (fun x => fun _ : Unit => x) fun _ _ => rfl)),
    (continuous_apply ()).comp (hc.comp (continuous_pi fun _ => continuous_id)), fun x => ?_⟩
  exact congrFun (hF fun _ => x) ()

theorem up_spec : Continuous (up k K) ∧ ∀ x : k, up k K (algebraMap k _ x) = algebraMap K _ (algebraMap k K x) :=
  Classical.epsilon_spec (p := fun f : FiniteAdeles₈ k →+ FiniteAdeles₈ K => Continuous f ∧ ∀ x : k, f (algebraMap k _ x) = algebraMap K _ (algebraMap k K x))
    exists_up

theorem up_mul (x y : FiniteAdeles₈ k) : up k K (x * y) = up k K x * up k K y := by
  have h := (up_spec (k := k) (K := K)).1
  refine ArtinSoluble.Z.K.Ad.denseRange_algebraMap.induction_on₂ (p := fun x y => up k K (x * y) = up k K x * up k K y)
    (isClosed_eq (h.comp (continuous_fst.mul continuous_snd)) ((h.comp continuous_fst).mul (h.comp continuous_snd)))
    (fun x y => ?_) x y
  simp only [← map_mul, up_spec.2]

variable (b : Module.Basis n k (SquareMatrix₂ N K))

omit [DecidableEq n] in
theorem lin_apply (x : n → FiniteAdeles₈ k) : lin b x = ∑ i, up k K (x i) • (b i).map (algebraMap K (FiniteAdeles₈ K)) := rfl

omit [DecidableEq n] in
theorem lin_smul (c : FiniteAdeles₈ k) (x : n → FiniteAdeles₈ k) : lin b (c • x) = up k K c • lin b x := by
  simp only [lin_apply, Pi.smul_apply, smul_eq_mul, up_mul, Finset.smul_sum, mul_smul]

omit [DecidableEq n] in
theorem lin_repr (l : SquareMatrix₂ N K) : (lin b fun i => algebraMap k _ (b.repr l i)) = l.map (algebraMap K _) := by
  conv_rhs => rw [← b.sum_repr l]
  refine Matrix.ext fun r s => ?_
  simp only [lin_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, up_spec.2, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul]

omit [DecidableEq n] in
theorem continuous_lin : Continuous (lin b) := by
  have h := (up_spec (k := k) (K := K)).1
  show Continuous fun x : n → FiniteAdeles₈ k => ∑ i, up k K (x i) • (b i).map (algebraMap K (FiniteAdeles₈ K))
  fun_prop

omit [DecidableEq n] in
theorem isHomeomorph_lin : IsHomeomorph (lin b) := by
  obtain ⟨F, hc, hF⟩ := exists_ext (a := Fin N × Fin N) (b := n)
    (AddMonoidHom.mk' (fun y : Fin N × Fin N → K => fun i => b.repr (Matrix.of fun r s => y (r, s)) i) fun y z => by
      funext i
      show b.repr _ i = _
      rw [show (Matrix.of fun r s => (y + z) (r, s)) = (Matrix.of fun r s => y (r, s)) + Matrix.of fun r s => z (r, s) from rfl,
        map_add, Finsupp.add_apply]
      rfl)
  let G : SquareMatrix₂ N (FiniteAdeles₈ K) → (n → FiniteAdeles₈ k) := fun y => F fun q => y q.1 q.2
  have hG : Continuous G := hc.comp (continuous_pi fun q => (continuous_apply q.2).comp (continuous_apply q.1))
  have e : ∀ l : SquareMatrix₂ N K, G (l.map (algebraMap K _)) = fun i => algebraMap k _ (b.repr l i) := fun l => hF fun q => l q.1 q.2
  have h1 : ∀ x, G (lin b x) = x := fun x => by
    refine congrFun (ArtinSoluble.Z.K.Ad.dense_diag.equalizer (f := ArtinSoluble.Z.K.Ad.diag (k := k) (n := n)) (hG.comp (continuous_lin b)) continuous_id (funext fun a => ?_)) x
    obtain ⟨l, rfl⟩ := b.equivFun.surjective a
    show G (lin b fun i => algebraMap k _ (b.repr l i)) = _
    rw [lin_repr, e]
    rfl
  have h2 : ∀ y, lin b (G y) = y := fun y => by
    have hd : DenseRange fun l : SquareMatrix₂ N K => l.map (algebraMap K (FiniteAdeles₈ K)) :=
      DenseRange.piMap fun _ => DenseRange.piMap fun _ => ArtinSoluble.Z.K.Ad.denseRange_algebraMap
    refine congrFun (hd.equalizer ((continuous_lin b).comp hG) continuous_id (funext fun l => ?_)) y
    show lin b (G (l.map _)) = _
    rw [e, lin_repr]
    rfl
  exact (⟨⟨lin b, G, h1, h2⟩, continuous_lin b, hG⟩ : (n → FiniteAdeles₈ k) ≃ₜ SquareMatrix₂ N (FiniteAdeles₈ K)).isHomeomorph

end ArtinAllFieldsLemmas.AdelicLinearHomeomorphism

theorem ArtinAllFieldsProofs.Z.X.headLin_holds : ArtinAllFieldsProofs.Z.X.HeadLin := by
  unfold ArtinAllFieldsProofs.Z.X.HeadLin
  intro k K n _ _ _ _ _ _ _ N b
  exact ⟨ArtinAllFieldsLemmas.AdelicLinearHomeomorphism.lin_smul b, ArtinAllFieldsLemmas.AdelicLinearHomeomorphism.lin_repr b, ArtinAllFieldsLemmas.AdelicLinearHomeomorphism.isHomeomorph_lin b⟩
