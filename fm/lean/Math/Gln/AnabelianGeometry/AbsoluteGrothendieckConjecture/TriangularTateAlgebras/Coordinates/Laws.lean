import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Coordinates.Main

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] {g : ℕ}

theorem co_both_inj {Z : Fin g → MvPowerSeries (Fin g) K} (h : Coord Z)
    {f f' : MvPowerSeries (Fin g ⊕ Fin g) K} (e : subst (both Z) f = subst (both Z) f') :
    f = f' := by
  obtain ⟨W, hW, -, hZW⟩ := co_inv h
  have hsL : HasSubst (fun i : Fin g => (X (Sum.inl i) : MvPowerSeries (Fin g ⊕ Fin g) K)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hsR : HasSubst (fun i : Fin g => (X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  refine co_inj_gen (co_both_const h.1) (co_both_const hW.1) (fun v => ?_) e
  cases v with
  | inl i =>
    show subst (both W) (inL (Z i)) = _
    rw [← inL_subst_eq_subst_both hW.1, hZW i]
    exact subst_X hsL i
  | inr i =>
    show subst (both W) (inR (Z i)) = _
    rw [← co_inR_subst hW.1, hZW i]
    exact subst_X hsR i

theorem addV_subst_eq_subst_both {Z : Fin g → MvPowerSeries (Fin g) K}
    {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K} (h : ∀ i, constantCoeff (Z i) = 0)
    (hF : ∀ i, constantCoeff (F i) = 0) (hL : Law Z F) (f : MvPowerSeries (Fin g) K) :
    addV (subst Z f) = subst (both Z) (subst F f) := by
  have hsZ : HasSubst Z := hasSubst_of_constantCoeff_zero h
  have hsF : HasSubst F := hasSubst_of_constantCoeff_zero hF
  have hsB : HasSubst (both Z) := hasSubst_of_constantCoeff_zero (co_both_const h)
  have hsS : HasSubst (fun i : Fin g =>
      (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K)) :=
    hasSubst_of_constantCoeff_zero fun _ => by simp
  simp only [addV]
  rw [subst_comp_subst_apply hsZ hsS, subst_comp_subst_apply hsF hsB]
  congr 1; funext i; exact hL i

theorem co_both_comp {Z Z' A : Fin g → MvPowerSeries (Fin g) K}
    (h' : ∀ i, constantCoeff (Z' i) = 0) (hA : ∀ i, constantCoeff (A i) = 0)
    (e : ∀ i, Z i = subst Z' (A i)) (f : MvPowerSeries (Fin g ⊕ Fin g) K) :
    subst (both Z) f = subst (both Z') (subst (both A) f) := by
  have hsA : HasSubst (both A) := hasSubst_of_constantCoeff_zero (co_both_const hA)
  have hsZ' : HasSubst (both Z') := hasSubst_of_constantCoeff_zero (co_both_const h')
  rw [subst_comp_subst_apply hsA hsZ']
  congr 1; funext v
  cases v with
  | inl i =>
    show inL (Z i) = subst (both Z') (inL (A i))
    rw [← inL_subst_eq_subst_both h' (A i), e i]
  | inr i =>
    show inR (Z i) = subst (both Z') (inR (A i))
    rw [← co_inR_subst h' (A i), e i]

def co_eps : Fin g ⊕ Fin g → MvPowerSeries (Fin g) K :=
  Sum.elim (fun l : Fin g => (X l : MvPowerSeries (Fin g) K)) (fun _ : Fin g => 0)

theorem co_law_unit {Z : Fin g → MvPowerSeries (Fin g) K}
    {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K} (h : Coord Z)
    (hF : ∀ i, constantCoeff (F i) = 0) (hL : Law Z F) (i : Fin g) :
    subst (co_eps (K := K)) (F i) = X i := by
  have hsZ : HasSubst Z := hasSubst_of_constantCoeff_zero h.1
  have hsB : HasSubst (both Z) := hasSubst_of_constantCoeff_zero (co_both_const h.1)
  have hsE : HasSubst (co_eps (K := K) (g := g)) :=
    hasSubst_of_constantCoeff_zero fun v => by cases v <;> simp [co_eps]
  have hsS : HasSubst (fun i : Fin g =>
      (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K)) :=
    hasSubst_of_constantCoeff_zero fun _ => by simp
  have hsL : HasSubst (fun i : Fin g => (X (Sum.inl i) : MvPowerSeries (Fin g ⊕ Fin g) K)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hsR : HasSubst (fun i : Fin g => (X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hfam : (fun k : Fin g => subst (co_eps (K := K))
      (X (Sum.inl k) + X (Sum.inr k) : MvPowerSeries (Fin g ⊕ Fin g) K)) = X := by
    funext k; rw [subst_add hsE, subst_X hsE, subst_X hsE]; simp [co_eps]
  have h1 : subst (co_eps (K := K)) (addV (Z i)) = Z i := by
    simp only [addV]; rw [subst_comp_subst_apply hsS hsE, hfam, subst_self]; rfl
  have h2 : subst (co_eps (K := K)) (subst (both Z) (F i)) = subst Z (subst (co_eps (K := K)) (F i)) := by
    rw [subst_comp_subst_apply hsB hsE, subst_comp_subst_apply hsE hsZ]
    congr 1; funext v
    cases v with
    | inl k =>
      show subst (co_eps (K := K)) (subst (fun l : Fin g => (X (Sum.inl l) : MvPowerSeries (Fin g ⊕ Fin g) K))
        (Z k)) = subst Z (X k)
      have hl : (fun l : Fin g => subst (co_eps (K := K))
          (X (Sum.inl l) : MvPowerSeries (Fin g ⊕ Fin g) K)) = X := by
        funext l; rw [subst_X hsE]; rfl
      rw [subst_comp_subst_apply hsL hsE, hl, subst_self, subst_X hsZ]; rfl
    | inr k =>
      show subst (co_eps (K := K)) (subst (fun l : Fin g => (X (Sum.inr l) : MvPowerSeries (Fin g ⊕ Fin g) K))
        (Z k)) = subst Z (0 : MvPowerSeries (Fin g) K)
      have hr : (fun l : Fin g => subst (co_eps (K := K))
          (X (Sum.inr l) : MvPowerSeries (Fin g ⊕ Fin g) K)) = 0 := by
        funext l; rw [subst_X hsE]; rfl
      rw [subst_comp_subst_apply hsR hsE, hr, subst_zero_of_constantCoeff_zero (h.1 k),
        ← coe_substAlgHom hsZ, map_zero]
  apply co_inj h
  rw [subst_X hsZ, ← h2, ← hL i, h1]

end

end AbsoluteGrothendieck.UltrametricPolydiscs
