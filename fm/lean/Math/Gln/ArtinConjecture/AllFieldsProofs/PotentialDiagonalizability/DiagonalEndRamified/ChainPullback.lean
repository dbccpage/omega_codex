import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RamifiedFibreCount
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped Classical

section abstract
variable {n : ℕ} {J J' : Type}

def mv (e : J' ≃ J') (R P : Fin n → ℤ) (s : Finset J') : J' → Fin n → ℤ :=
  ∑ a ∈ s, (Pi.single (e a) R - Pi.single a P)

theorem mv_apply (e : J' ≃ J') (R P : Fin n → ℤ) (s : Finset J') (φ : J') :
    mv e R P s φ = (if e.symm φ ∈ s then R else 0) - (if φ ∈ s then P else 0) := by
  unfold mv
  simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.sum_ite_eq s (e.symm φ) (fun _ => R)]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : φ = e a
    · subst h; simp
    · have h' : e.symm φ ≠ a := fun c => h (by rw [← c]; simp)
      simp [h, h']
  · rw [← Finset.sum_ite_eq s φ (fun _ => P)]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : φ = a
    · subst h; simp
    · simp [h]

theorem step_pull [Finite J'] (p : ℕ) (prev : J → J) (prev' : J' → J') (r : J' → J)
    (hinj : Function.Injective prev) (hinj' : Function.Injective prev') (hc : ∀ φ, r (prev' φ) = prev (r φ))
    (hf : ∀ ψ, prev ψ ≠ ψ) (Λ v v' : J → Fin n → ℤ) (h : PhiModuleTheory.P.Step p prev Λ v v') :
    Relation.ReflTransGen (PhiModuleTheory.P.Step p prev' fun φ => Λ (r φ)) (fun φ => v (r φ)) fun φ => v' (r φ) := by
  have : Fintype J' := Fintype.ofFinite J'
  obtain ⟨hv, hv', ψ, ψ', x, y, e0, ne, rfl⟩ := h
  have hbij : Function.Bijective prev' := Finite.injective_iff_bijective.mp hinj'
  let e : J' ≃ J' := Equiv.ofBijective prev' hbij
  have he : ∀ a, e a = prev' a := fun _ => rfl
  have hne : ψ ≠ ψ' := fun c => hf ψ' (e0.trans c)
  let R : Fin n → ℤ := PhiModuleTheory.P.root x y
  let P : Fin n → ℤ := (p : ℤ) • PhiModuleTheory.P.root x y
  let F : Finset J' := Finset.univ.filter fun a => r a = ψ'
  have hF : ∀ a, a ∈ F ↔ r a = ψ' := fun a => by simp [F]
  have hrs : ∀ φ, r φ = prev (r (e.symm φ)) := fun φ => by
    rw [← hc, ← he, Equiv.apply_symm_apply]
  have hsF : ∀ φ, e.symm φ ∈ F ↔ r φ = ψ := fun φ => by
    rw [hF, hrs φ, ← e0]
    exact ⟨fun h => by rw [h], fun h => hinj h⟩
  let V' : J → Fin n → ℤ := v + Pi.single ψ (PhiModuleTheory.P.root x y) - Pi.single ψ' ((p : ℤ) • PhiModuleTheory.P.root x y)
  have hV' : ∀ χ, PhiModuleTheory.P.InP (Λ χ) (V' χ) := hv'
  have hv'1 : ∀ χ, V' χ = v χ + (if χ = ψ then R else 0) - (if χ = ψ' then P else 0) := by
    intro χ
    by_cases h1 : χ = ψ
    · rw [h1]; simp [V', hne, R]
    · by_cases h2 : χ = ψ'
      · rw [h2]; simp [V', hne.symm, P]
      · simp [V', h1, h2]
  let u : Finset J' → J' → Fin n → ℤ := fun s => (fun φ => v (r φ)) + mv e R P s
  have hu : ∀ s φ, u s φ = v (r φ) + ((if e.symm φ ∈ s then R else 0) - (if φ ∈ s then P else 0)) := by
    intro s φ; simp only [u, Pi.add_apply, mv_apply]
  have hin : ∀ s, s ⊆ F → ∀ φ, PhiModuleTheory.P.InP (Λ (r φ)) (u s φ) := by
    intro s hs φ
    rw [hu]
    by_cases h1 : φ ∈ s
    · have hr : r φ = ψ' := (hF φ).1 (hs h1)
      have h2 : e.symm φ ∉ s := fun c => hne (((hsF φ).1 (hs c)).symm.trans hr)
      have := hV' (r φ)
      rw [hv'1, hr, if_neg hne.symm, if_pos rfl] at this
      rw [if_neg h2, if_pos h1, hr]
      convert this using 1; abel
    · by_cases h2 : e.symm φ ∈ s
      · have hr : r φ = ψ := (hsF φ).1 (hs h2)
        have := hV' (r φ)
        rw [hv'1, hr, if_pos rfl, if_neg hne] at this
        rw [if_pos h2, if_neg h1, hr]
        convert this using 1; abel
      · rw [if_neg h2, if_neg h1]
        convert hv (r φ) using 1; abel
  have key : ∀ s, s ⊆ F → Relation.ReflTransGen (PhiModuleTheory.P.Step p prev' fun φ => Λ (r φ)) (fun φ => v (r φ)) (u s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have : u ∅ = fun φ => v (r φ) := by
        funext φ; rw [hu]; simp
      rw [this]
    | insert a s ha ih =>
      intro hs
      have hs' : s ⊆ F := fun z hz => hs (Finset.mem_insert_of_mem hz)
      refine (ih hs').tail ⟨hin s hs', hin _ hs, e a, a, x, y, (he a).symm, ne, ?_⟩
      simp only [u, mv, Finset.sum_insert ha]
      abel
  have hend : u F = fun φ => V' (r φ) := by
    funext φ
    rw [hu, hv'1]
    by_cases c1 : r φ = ψ
    · have c2 : ¬ r φ = ψ' := fun c => hne (c1.symm.trans c)
      rw [if_pos ((hsF φ).2 c1), if_neg (mt (hF φ).1 c2), if_pos c1, if_neg c2]; abel
    · by_cases c2 : r φ = ψ'
      · rw [if_neg (mt (hsF φ).1 c1), if_pos ((hF φ).2 c2), if_neg c1, if_pos c2]; abel
      · rw [if_neg (mt (hsF φ).1 c1), if_neg (mt (hF φ).1 c2), if_neg c1, if_neg c2]; abel
  rw [← hend]
  exact key F (subset_refl F)

theorem chain_pull [Finite J'] (p : ℕ) (prev : J → J) (prev' : J' → J') (r : J' → J)
    (hinj : Function.Injective prev) (hinj' : Function.Injective prev') (hc : ∀ φ, r (prev' φ) = prev (r φ))
    (hf : ∀ ψ, prev ψ ≠ ψ) (Λ a b : J → Fin n → ℤ) (h : Relation.ReflTransGen (PhiModuleTheory.P.Step p prev Λ) a b) :
    Relation.ReflTransGen (PhiModuleTheory.P.Step p prev' fun φ => Λ (r φ)) (fun φ => a (r φ)) fun φ => b (r φ) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (step_pull p prev prev' r hinj hinj' hc hf Λ _ _ hs)
end abstract

section concrete
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem prevComponent_injective_of_field (E : PadicCoeffField p) : Function.Injective (frobeniusInvComponent : SpecialFibreComponents E → SpecialFibreComponents E) := by
  intro a b h
  ext x
  have := congrArg (fun f : SpecialFibreComponents E => f x) h
  exact (frobeniusEquiv (Fl p) p).symm.injective this

theorem prevComponent_comp_inclusion {E E' : PadicCoeffField p} (hEE : E ≤ E') (φ : SpecialFibreComponents E') :
    (frobeniusInvComponent φ).comp (inc hEE) = frobeniusInvComponent (φ.comp (inc hEE)) := by
  ext x; rfl

theorem noFix {E E' : PadicCoeffField p} (hEE : E ≤ E') (hf : ∀ ψ : SpecialFibreComponents E, frobeniusInvComponent ψ ≠ ψ) : ∀ ψ' : SpecialFibreComponents E', frobeniusInvComponent ψ' ≠ ψ' := by
  intro ψ' h
  apply hf (ψ'.comp (inc hEE))
  rw [← prevComponent_comp_inclusion, h]

variable {𝒦 E 𝒦' E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E]
  [FiniteDimensional ℚ_[p] 𝒦'] [FiniteDimensional ℚ_[p] E']

theorem cs_sub (X : DistinguishedElementData 𝒦 E) (X' : DistinguishedElementData 𝒦' E') (hEE : E ≤ E') {D : ℕ} (b : SgK 𝒦 E × Fin D ≃ SgK 𝒦' E')
    {N : ℕ} (st : Fin N → SgK 𝒦 E × ℕ) (m : ℕ)
    (hcnt : ∀ (τ : SgK 𝒦 E) (ψ' : SpecialFibreComponents E'), (Finset.univ.filter fun c : Fin D => ψ' = X'.j (b (τ, c))).card =
      if ψ'.comp (inc hEE) = X.j τ then m else 0)
    (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) :
    PhiModuleTheory.P.A1.cs (X'.sf n (stSub b st)) (activeSteps X' (stSub b st)) (wSub hEE w) =
      fun ψ' => ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w) (ψ'.comp (inc hEE)) := by
  funext ψ' l
  have hdm : ∀ q : Fin N × Fin D, (finProdFinEquiv q).divNat = q.1 ∧ (finProdFinEquiv q).modNat = q.2 := by
    intro q
    have := finProdFinEquiv.symm_apply_apply q
    rw [finProdFinEquiv_symm_apply] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  show ((PadicHodge.TriangularMinors.cn fun k : Fin (N * D) => ψ' = X'.j (b ((st k.divNat).1, k.modNat)) ∧
      ((w (ψ'.comp (inc hEE)) k.divNat)⁻¹ l).val < (st k.divNat).2 : ℕ) : ℤ) =
    (m : ℤ) * ((PadicHodge.TriangularMinors.cn fun i : Fin N => ψ'.comp (inc hEE) = X.j (st i).1 ∧
      ((w (ψ'.comp (inc hEE)) i)⁻¹ l).val < (st i).2 : ℕ) : ℤ)
  simp only [PadicHodge.TriangularMinors.cn, Finset.card_filter]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [hdm]
  have key : ∀ i : Fin N, (∑ c : Fin D, if (ψ' = X'.j (b ((st i).1, c)) ∧
      ((w (ψ'.comp (inc hEE)) i)⁻¹ l).val < (st i).2) then 1 else 0) =
      m * (if (ψ'.comp (inc hEE) = X.j (st i).1 ∧ ((w (ψ'.comp (inc hEE)) i)⁻¹ l).val < (st i).2) then 1 else 0) := by
    intro i
    have h := hcnt (st i).1 ψ'
    rw [Finset.card_filter] at h
    by_cases hQ : ((w (ψ'.comp (inc hEE)) i)⁻¹ l).val < (st i).2
    · simp only [hQ, and_true]
      refine Eq.trans (h : _) ?_
      split_ifs <;> simp
    · simp only [hQ, and_false, if_false, Finset.sum_const_zero, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum]
  push_cast
  ring

theorem ram_pull [Finite (SpecialFibreComponents E')] (X : DistinguishedElementData 𝒦 E) (X' : DistinguishedElementData 𝒦' E') (hEE : E ≤ E') {D : ℕ}
    (b : SgK 𝒦 E × Fin D ≃ SgK 𝒦' E') {N : ℕ} (st : Fin N → SgK 𝒦 E × ℕ) (m : ℕ)
    (hcnt : ∀ (τ : SgK 𝒦 E) (ψ' : SpecialFibreComponents E'), (Finset.univ.filter fun c : Fin D => ψ' = X'.j (b (τ, c))).card =
      if ψ'.comp (inc hEE) = X.j τ then m else 0)
    (hf : ∀ ψ : SpecialFibreComponents E, frobeniusInvComponent ψ ≠ ψ) (w w' : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n))
    (h : Relation.ReflTransGen (PhiModuleTheory.P.Step p frobeniusInvComponent ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) fun _ _ => 1))
      ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w) ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w')) :
    Relation.ReflTransGen
      (PhiModuleTheory.P.Step p frobeniusInvComponent (PhiModuleTheory.P.A1.cs (X'.sf n (stSub b st)) (activeSteps X' (stSub b st)) fun _ _ => 1))
      (PhiModuleTheory.P.A1.cs (X'.sf n (stSub b st)) (activeSteps X' (stSub b st)) (wSub hEE w))
      (PhiModuleTheory.P.A1.cs (X'.sf n (stSub b st)) (activeSteps X' (stSub b st)) (wSub hEE w')) := by
  have key := chain_pull p frobeniusInvComponent frobeniusInvComponent (fun φ : SpecialFibreComponents E' => φ.comp (inc hEE)) (prevComponent_injective_of_field E) (prevComponent_injective_of_field E')
    (fun φ => prevComponent_comp_inclusion hEE φ) hf _ _ _ h
  have e0 : PhiModuleTheory.P.A1.cs (X'.sf n (stSub b st)) (activeSteps X' (stSub b st)) (fun _ _ => 1) =
      fun ψ' => ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) fun _ _ => 1) (ψ'.comp (inc hEE)) :=
    cs_sub X X' hEE b st m hcnt (fun _ _ => 1)
  rw [e0, cs_sub X X' hEE b st m hcnt w, cs_sub X X' hEE b st m hcnt w']
  exact key
end concrete
end ArtinAllFieldsProofs.RamifiedFibreCount
