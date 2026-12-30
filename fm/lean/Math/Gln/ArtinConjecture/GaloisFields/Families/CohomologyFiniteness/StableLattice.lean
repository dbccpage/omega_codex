import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.ArithmeticGroupFiniteComplex
open AdelicSymplecticBasics (Pl Fv)
section loc
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {N : ℕ}

theorem exists_s (X : Finset (Fv F v)) : ∃ s ∈ v.adicCompletionIntegers F, s ≠ 0 ∧
    ∀ x ∈ X, s * x ∈ v.adicCompletionIntegers F := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | insert a X ha ih =>
    obtain ⟨s, hs, hs0, h⟩ := ih
    by_cases hx : a ∈ v.adicCompletionIntegers F
    · refine ⟨s, hs, hs0, fun x hx' => ?_⟩
      rcases Finset.mem_insert.1 hx' with rfl | hx'
      · exact mul_mem hs hx
      · exact h x hx'
    · have ha0 : a ≠ 0 := fun e => hx (e ▸ zero_mem _)
      have hi : a⁻¹ ∈ v.adicCompletionIntegers F :=
        ((v.adicCompletionIntegers F).mem_or_inv_mem a).resolve_left hx
      refine ⟨s * a⁻¹, mul_mem hs hi, mul_ne_zero hs0 (inv_ne_zero ha0), fun x hx' => ?_⟩
      rcases Finset.mem_insert.1 hx' with rfl | hx'
      · rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]; exact hs
      · rw [mul_right_comm]; exact mul_mem (h x hx') hi

def lat (H : Subgroup (GL (Fin N) (Fv F v))) : Submodule (v.adicCompletionIntegers F) (Fin N → v.adicCompletionIntegers F) where
  carrier := {x | ∀ u ∈ H, ∀ i, ((u : Matrix (Fin N) (Fin N) (Fv F v)) *ᵥ fun j => (x j : Fv F v)) i ∈
    v.adicCompletionIntegers F}
  add_mem' {x y} hx hy u hu i := by
    have e : (fun j => ((x + y) j : Fv F v)) = (fun j => (x j : Fv F v)) + fun j => (y j : Fv F v) := by
      funext j; simp
    rw [e, mulVec_add]; exact add_mem (hx u hu i) (hy u hu i)
  zero_mem' u hu i := by
    show ((u : Matrix (Fin N) (Fin N) (Fv F v)) *ᵥ (0 : Fin N → Fv F v)) i ∈ _
    rw [mulVec_zero]; exact zero_mem _
  smul_mem' c x hx u hu i := by
    have e : (fun j => ((c • x) j : Fv F v)) = (c : Fv F v) • fun j => (x j : Fv F v) := by
      funext j; simp
    rw [e, mulVec_smul]; simpa using mul_mem c.2 (hx u hu i)

theorem loc_conj (H : Subgroup (GL (Fin N) (Fv F v))) (T : Finset (GL (Fin N) (Fv F v)))
    (hT : ∀ u ∈ H, ∃ t ∈ T, t⁻¹ * u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) :
    ∃ g : GL (Fin N) (Fv F v), ∀ u ∈ H, g⁻¹ * u * g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
  classical
  obtain ⟨s, hs, hs0, hX⟩ := exists_s v (T.biUnion fun t => Finset.univ.image fun p : Fin N × Fin N =>
    (t : Matrix (Fin N) (Fin N) (Fv F v)) p.1 p.2)
  have hsu : ∀ u ∈ H, ∀ i j, s * (u : Matrix (Fin N) (Fin N) (Fv F v)) i j ∈ v.adicCompletionIntegers F := by
    intro u hu i j
    obtain ⟨t, ht, hk⟩ := hT u hu
    have e : u = t * (t⁻¹ * u) := by group
    have hk' := (SymplecticTransfer.mem_integralGLSubgroup.1 hk).1
    rw [e, Units.val_mul, mul_apply, Finset.mul_sum]
    refine sum_mem fun l _ => ?_
    rw [← mul_assoc]
    refine mul_mem (hX _ (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨(i, l), Finset.mem_univ _, rfl⟩⟩)) ?_
    exact (SymplecticTransfer.mem_int_iff _).2 (hk' l j)
  set L := lat v H
  let sO : v.adicCompletionIntegers F := ⟨s, hs⟩
  have hsO : sO ≠ 0 := fun e => hs0 (congrArg Subtype.val e)
  have hek : ∀ k, (Pi.single k sO : Fin N → v.adicCompletionIntegers F) ∈ L := by
    intro k u hu i
    have e : (fun j => ((Pi.single k sO : Fin N → v.adicCompletionIntegers F) j : Fv F v)) = Pi.single k s := by
      funext j; by_cases h : j = k
      · subst h; simp [sO]
      · simp [h]
    rw [e, mulVec_single]
    simpa [Matrix.col, mul_comm] using hsu u hu i k
  let f : Fin N → L := fun k => ⟨Pi.single k sO, hek k⟩
  have hli : LinearIndependent (v.adicCompletionIntegers F) f := by
    refine LinearIndependent.of_comp L.subtype ?_
    refine Fintype.linearIndependent_iff.2 fun c hc k => ?_
    have := congrFun hc k
    simp [f, Finset.sum_apply, Pi.single_apply] at this
    exact this.resolve_right hsO
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun (v.adicCompletionIntegers F) (Fin N)) L
  have hn : n = N := by
    have h1 : Module.finrank (v.adicCompletionIntegers F) L = n := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have h2 := Submodule.finrank_le L
    rw [Module.finrank_fin_fun] at h2
    have h3 := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at h3
    omega
  let b' := b.reindex (finCongr hn)
  let G : Matrix (Fin N) (Fin N) (Fv F v) := of fun i j => ((b' j : Fin N → v.adicCompletionIntegers F) i : Fv F v)
  have hrep : ∀ y : L, (fun i => ((y : Fin N → v.adicCompletionIntegers F) i : Fv F v)) =
      G *ᵥ fun j => (b'.repr y j : Fv F v) := by
    intro y
    funext i
    have h := congrArg (fun z : L => ((z : Fin N → v.adicCompletionIntegers F) i : Fv F v)) (b'.sum_repr y)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    have e : ∀ (s : Finset (Fin N)) (g : Fin N → v.adicCompletionIntegers F),
        ((∑ x ∈ s, g x : v.adicCompletionIntegers F) : Fv F v) = ∑ x ∈ s, (g x : Fv F v) :=
      fun s g => map_sum (v.adicCompletionIntegers F).subtype g s
    rw [e]
    simp [G, mulVec, dotProduct, mul_comm]
  let A : Matrix (Fin N) (Fin N) (Fv F v) := of fun j k => (b'.repr (f k) j : Fv F v)
  have hGA : G * A = s • (1 : Matrix (Fin N) (Fin N) (Fv F v)) := by
    ext i k
    have h := congrFun (hrep (f k)) i
    have e1 : (G * A) i k = (G *ᵥ fun j => (b'.repr (f k) j : Fv F v)) i := by
      simp [A, mul_apply, mulVec, dotProduct]
    rw [e1, ← h]
    by_cases hik : i = k
    · subst hik; simp [f, sO]
    · simp [f, hik, one_apply]
  let Gi : Matrix (Fin N) (Fin N) (Fv F v) := s⁻¹ • A
  have h1 : G * Gi = 1 := by
    rw [Matrix.mul_smul, hGA, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  have h2 : Gi * G = 1 := mul_eq_one_comm.1 h1
  let g : GL (Fin N) (Fv F v) := ⟨G, Gi, h1, h2⟩
  have key : ∀ u ∈ H, SymplecticTransfer.IsIntegralMatrix₃ v ((g⁻¹ * u * g : GL (Fin N) (Fv F v)) : Matrix (Fin N) (Fin N) (Fv F v)) := by
    intro u hu
    let uL : Fin N → L := fun l => ⟨fun i => ⟨((u : Matrix (Fin N) (Fin N) (Fv F v)) *ᵥ
        fun j => ((b' l : Fin N → v.adicCompletionIntegers F) j : Fv F v)) i, (b' l).2 u hu i⟩, by
      intro u' hu' i
      show ((u' : Matrix (Fin N) (Fin N) (Fv F v)) *ᵥ ((u : Matrix (Fin N) (Fin N) (Fv F v)) *ᵥ _)) i ∈ _
      rw [mulVec_mulVec, ← Units.val_mul]
      exact (b' l).2 (u' * u) (mul_mem hu' hu) i⟩
    let C : Matrix (Fin N) (Fin N) (Fv F v) := of fun j l => (b'.repr (uL l) j : Fv F v)
    have huG : (u : Matrix (Fin N) (Fin N) (Fv F v)) * G = G * C := by
      ext i l
      have h := congrFun (hrep (uL l)) i
      have e1 : ((u : Matrix (Fin N) (Fin N) (Fv F v)) * G) i l = ((uL l : Fin N → v.adicCompletionIntegers F) i : Fv F v) := by
        simp [uL, G, mul_apply, mulVec, dotProduct]
      have e2 : (G * C) i l = (G *ᵥ fun j => (b'.repr (uL l) j : Fv F v)) i := by
        simp [C, mul_apply, mulVec, dotProduct]
      rw [e1, e2, h]
    have hv : ((g⁻¹ * u * g : GL (Fin N) (Fv F v)) : Matrix (Fin N) (Fin N) (Fv F v)) = C := by
      show Gi * (u : Matrix (Fin N) (Fin N) (Fv F v)) * G = C
      rw [Matrix.mul_assoc, huG, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [hv]
    intro j l
    exact (SymplecticTransfer.mem_int_iff _).1 (b'.repr (uL l) j).2
  refine ⟨g, fun u hu => SymplecticTransfer.mem_integralGLSubgroup.2 ⟨key u hu, ?_⟩⟩
  have e : (g⁻¹ * u * g)⁻¹ = g⁻¹ * u⁻¹ * g := by group
  rw [e]
  exact key _ (inv_mem hu)

end loc
end ArtinGaloisProofs.ArithmeticGroupFiniteComplex
