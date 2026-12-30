import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set

private theorem strictMono_rank_forgetConfiguration (hRk : BraidGroupFact1) {I J : Type} {n m : ℕ} (e : I ≃ Fin n) (e' : J ≃ Fin m)
    (j : I ↪ J) (a : PlaneConfiguration J) :
    StrictMono fun i => rk e' a (j ((rk e (forgetConfiguration j a)).symm i)) := by
  intro x y h
  refine ((hRk J m e' a).1 _ _).2 (((hRk I n e (forgetConfiguration j a)).1 _ _).1 ?_)
  simpa using h

private theorem rank_forget_of_card_eq (hRk : BraidGroupFact1) {I J : Type} {n : ℕ} (e : I ≃ Fin n) (e' : J ≃ Fin n)
    (j : I ↪ J) (a : PlaneConfiguration J) (x : I) : rk e' a (j x) = rk e (forgetConfiguration j a) x := by
  have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
  have h1 := Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_univ _) (strictMono_rank_forgetConfiguration hRk e e' j a)
  have h2 := Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_univ _) (strictMono_id (α := Fin n))
  simpa using congrFun (h1.trans h2.symm) (rk e (forgetConfiguration j a) x)

private theorem rank_forget_succAbove (hRk : BraidGroupFact1) {I J : Type} {n : ℕ} (e : I ≃ Fin n) (e' : J ≃ Fin (n + 1))
    (j : I ↪ J) (u : J) (hu : u ∉ range j) (a : PlaneConfiguration J) (x : I) :
    rk e' a (j x) = (rk e' a u).succAbove (rk e (forgetConfiguration j a) x) := by
  have hc : (Finset.univ.erase (rk e' a u)).card = n := by simp
  have h1 := Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_erase.2
    ⟨fun h => hu ⟨_, (rk e' a).injective h⟩, Finset.mem_univ _⟩) (strictMono_rank_forgetConfiguration hRk e e' j a)
  have h2 := Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_erase.2
    ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩) (Fin.strictMono_succAbove (rk e' a u))
  simpa using congrFun (h1.trans h2.symm) (rk e (forgetConfiguration j a) x)

private theorem mo_apply_rk {I : Type} {n : ℕ} (e : I ≃ Fin (n + 1)) (a b : PlaneConfiguration I) (x : I) :
    mo e a b (rk e a x) = rk e b x := by simp [mo]

theorem braid_forget_of (braidFirstLemma : BraidGroupFact2) (hEr : ErasingStatement) (hRk : BraidGroupFact1) (hPos : Pos) (braidPermutation₂ : BraidPermutationStatement) (hHol : Hol) (hHolNat : HolNat) :
    BrF := by
  intro I n e
  have hI : IsHol (braidOfConfPair e) (br e) := hHol _ _ _ (braidFirstLemma I n e).1
  constructor
  · intro J e' j
    have hJ : IsHol (braidOfConfPair e') (br e') := hHol _ _ _ (braidFirstLemma J n e').1
    have key := hHolNat _ _ _ _ _ _ _ _ (forgetConfiguration j) (MonoidHom.id _) (fun _ => 1) hJ hI (by
      intro p
      refine Eventually.of_forall fun q => ?_
      have : mo e (forgetConfiguration j p) (forgetConfiguration j q) = mo e' p q := by
        refine Equiv.ext fun i => ?_
        obtain ⟨x, rfl⟩ := (rk e (forgetConfiguration j p)).surjective i
        rw [mo_apply_rk, ← rank_forget_of_card_eq hRk e e' j p, mo_apply_rk, rank_forget_of_card_eq hRk e e' j q]
      simp [braidOfConfPair, this])
    refine PresentedGroup.ext (rels := pRel (PlaneConfiguration J)) ?_
    rintro ⟨x, y, γ⟩
    have := key x y _ ⟨γ, rfl⟩
    simp only [one_mul, inv_one, mul_one, MonoidHom.id_apply] at this
    exact this
  · rintro J e' j u hu a b _ ⟨γ, rfl⟩
    have hJ : IsHol (braidOfConfPair e') (br e') := hHol _ _ _ (braidFirstLemma J _ e').1
    obtain ⟨⟨ψ₀, h₀⟩, hv⟩ := hJ a b γ
    obtain ⟨ψ, hψ, h0⟩ : ∃ ψ, Prim (braidOfConfPair e') γ ψ ∧ ψ 0 = 1 :=
      ⟨fun s => ψ₀ s * (ψ₀ 0)⁻¹, fun t => (h₀ t).mono fun s hs => by
        simp only [hs, mul_assoc], mul_inv_cancel _⟩
    have hlc : IsLocallyConstant fun s => (rk e' (γ s)).symm (braidPermutation _ (ψ s) (rk e' a u)) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => (hψ t).mono fun s hs => ?_
      rw [hs, map_mul, braidOfConfPair, (hPos _).2]
      simp [mo]
    have hp : ∀ s, braidPermutation _ (ψ s) (rk e' a u) = rk e' (γ s) u := by
      intro s
      have := hlc.apply_eq_of_preconnectedSpace s 0
      simp only [h0, map_one, γ.source, Equiv.Perm.one_apply, Equiv.symm_apply_apply] at this
      exact (Equiv.symm_apply_eq _).1 this
    have h1 : ∀ k, er n 1 k = 1 := by
      intro k
      have := (hEr n).1.1 1 1 k
      simpa using this
    have hχ : Prim (braidOfConfPair e) (γ.map (forgetConfiguration j).continuous) fun s => er n (ψ s) (rk e' a u) := by
      refine fun t => (hψ t).mono fun s hs => ?_
      show er n (ψ s) _ = braidOfConfPair e (forgetConfiguration j (γ t)) (forgetConfiguration j (γ s)) * er n (ψ t) _
      rw [hs, (hEr n).1.1, hp]
      congr 1
      refine (hEr n).2 _ _ _ fun i => ?_
      obtain ⟨x, rfl⟩ := (rk e (forgetConfiguration j (γ t))).surjective i
      rw [← rank_forget_succAbove hRk e e' j u hu, mo_apply_rk, mo_apply_rk, mo_apply_rk, rank_forget_succAbove hRk e e' j u hu]
    have hm : umap (forgetConfiguration j) (discretePathClass γ) = discretePathClass (γ.map (forgetConfiguration j).continuous) := PathGroupoidUniversalGroup.lift_apply_ucls _ _ _ γ
    rw [hm, (hI _ _ _).2 _ hχ, hv ψ hψ]
    simp [h0, h1]

end PadicSections.GrothendieckTeichmullerTheory.T
