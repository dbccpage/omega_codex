import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.HeisenbergGroup.EndomorphismSpan

noncomputable section

namespace PadicSections.G.HeisenbergEigenspaces
open PadicSections.G.ThetaVarieties PadicSections.G.HeisenbergRepresentation PadicSections.G.HeisenbergCommutatorScalar PadicSections.G.HeisenbergCharacterExtension Polynomial

variable {k G V : Type} [Field k] [AddCommGroup G] [AddCommGroup V] [Module k V]
  {e : G → G → kˣ} {T : G → V ≃ₗ[k] V}

theorem mem_simultaneousEigenspace (W : AddSubgroup G) (α : G → k) (v : V) :
    v ∈ JointEigenspace₅ T W α ↔ ∀ a ∈ W, T a v = α a • v := by
  simp [JointEigenspace₅, Submodule.mem_iInf]

theorem Eg_congr_of_eqOn (W : AddSubgroup G) {α α' : G → k} (h : ∀ a ∈ W, α a = α' a) :
    JointEigenspace₅ T W α = JointEigenspace₅ T W α' := by
  ext v; simp only [mem_simultaneousEigenspace]
  exact forall₂_congr fun a ha => by rw [h a ha]

theorem map_simultaneousEigenspace (hy : Hy e T) (W : AddSubgroup G) (α : G → k) (b : G) :
    (JointEigenspace₅ T W α).map (T b : V →ₗ[k] V) = JointEigenspace₅ T W fun a => (e a b : k) * α a := by
  ext w
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_simultaneousEigenspace]
  constructor
  · rintro ⟨v, hv, rfl⟩ a ha
    rw [hy.cm, hv a ha, map_smul, smul_smul]
  · intro hw
    refine ⟨(T b).symm w, fun a ha => ?_, by simp⟩
    have h1 := hy.cm a b ((T b).symm w)
    rw [LinearEquiv.apply_symm_apply, hw a ha, ← smul_smul] at h1
    have h2 := smul_right_injective V (e a b).ne_zero h1
    have h3 := congrArg (T b).symm h2
    simpa using h3.symm

theorem pow_scal (hy : Hy e T) (a : G) (n : ℕ) :
    ∃ c : kˣ, ∀ v, T (n • a) v = (c : k) • (((T a : V →ₗ[k] V) : Module.End k V) ^ n) v := by
  induction n with
  | zero =>
    obtain ⟨c, hc⟩ := t_zero hy
    exact ⟨c, fun v => by simpa using hc v⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := hy.ml a (n • a)
    refine ⟨d * c, fun v => ?_⟩
    rw [succ_nsmul', hd, hc, map_smul, pow_succ', Module.End.mul_apply, smul_smul]
    simp

theorem semis [Finite G] (hy : Hy e T) (a : G) :
    Module.End.IsSemisimple ((T a : V →ₗ[k] V) : Module.End k V) := by
  obtain ⟨c, hc⟩ := pow_scal hy a (Nat.card G)
  obtain ⟨c0, hc0⟩ := t_zero hy
  set N := Nat.card G
  have hN : ∀ v, (((T a : V →ₗ[k] V) : Module.End k V) ^ N) v = ((c⁻¹ * c0 : kˣ) : k) • v := by
    intro v
    have h := hc v
    rw [card_nsmul_eq_zero', hc0] at h
    rw [Units.val_mul, ← smul_smul, h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul]
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := X ^ N - C ((c⁻¹ * c0 : kˣ) : k))
  · exact (separable_X_pow_sub_C _ hy.card (Units.ne_zero _)).squarefree
  · ext v
    simp [hN]
    rw [smul_smul, mul_comm, sub_self]

theorem sup_top [Finite G] [FiniteDimensional k V] [IsAlgClosed k] (hy : Hy e T)
    (W : AddSubgroup G) (hW : ∀ a ∈ W, ∀ b ∈ W, e a b = 1) : (⨆ α, JointEigenspace₅ T W α) = ⊤ := by
  let f : W → Module.End k V := fun i => ((T i : V →ₗ[k] V) : Module.End k V)
  have hc : Pairwise fun i j => Commute (f i) (f j) := by
    intro i j _
    ext v
    simp only [f, Module.End.mul_apply, LinearEquiv.coe_coe]
    rw [hy.cm, hW _ i.2 _ j.2]; simp
  have h := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    f hc (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)
  have hs : ∀ (i : W) μ, (f i).maxGenEigenspace μ = (f i).eigenspace μ := fun i μ =>
    (semis hy i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  simp only [hs] at h
  rw [eq_top_iff, ← h]
  refine iSup_le fun χ => ?_
  classical
  let α : G → k := fun a => if ha : a ∈ W then χ ⟨a, ha⟩ else 0
  refine le_trans ?_ (le_iSup _ α)
  intro v hv
  rw [mem_simultaneousEigenspace]
  intro a ha
  have := (Submodule.mem_iInf _).mp hv ⟨a, ha⟩
  rw [Module.End.mem_eigenspace_iff] at this
  simpa [α, ha, f] using this

end PadicSections.G.HeisenbergEigenspaces
