import Gln.ArtinConjecture.GaloisFields.Statements.ChainIndependence.IntegralChains
import Gln.ArtinConjecture.GaloisFields.Topology.LabelledChains.LabelValues
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortRegion.Hadamard
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntegralChainIndependence
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinSoluble.Z.K (cob)

section
variable {I J A : Type} [AddCommGroup A]

theorem cob_sub' (G G' : List I → A) (s : List I) : cob (fun u => G u - G' u) s = cob G s - cob G' s := by
  induction s generalizing G G' with
  | nil => simp [cob]
  | cons x s ih =>
    simp only [cob]
    rw [ih]
    abel

theorem cob_map' (f : J → I) (G : List I → A) (s : List J) :
    cob (fun u => G (u.map f)) s = cob G (s.map f) := by
  induction s generalizing G with
  | nil => simp [cob]
  | cons x s ih =>
    simp only [cob, List.map_cons]
    rw [← ih]

theorem cob_eval {T : Type} (G : List I → T → A) (x : T) (s : List I) :
    cob (fun u => G u x) s = cob G s x := by
  induction s generalizing G with
  | nil => simp [cob]
  | cons y s ih =>
    simp only [cob, Pi.sub_apply]
    rw [← ih]

def prism (G : List I → A) : List (I × I) → A
  | [] => 0
  | x :: s => G (x.1 :: x.2 :: s.map Prod.snd) - prism (fun u => G (x.1 :: u)) s

theorem prism_sub (G G' : List I → A) (s : List (I × I)) :
    prism (fun u => G u - G' u) s = prism G s - prism G' s := by
  induction s generalizing G G' with
  | nil => simp [prism]
  | cons x s ih =>
    simp only [prism]
    rw [ih]
    abel

theorem prism_id (G : List I → A) (s : List (I × I)) :
    prism (cob G) s + cob (prism G) s = G (s.map Prod.snd) - G (s.map Prod.fst) := by
  induction s generalizing G with
  | nil => simp [prism, cob]
  | cons x s ih =>
    have h1 : (fun u => cob G (x.1 :: u)) = fun u => G u - cob (fun t => G (x.1 :: t)) u := rfl
    have h2 : (fun u => prism G (x :: u)) =
        fun u => G (x.1 :: x.2 :: u.map Prod.snd) - prism (fun t => G (x.1 :: t)) u := rfl
    have h3 := ih (fun t => G (x.1 :: t))
    have h4 := cob_map' Prod.snd (fun t => G (x.1 :: x.2 :: t)) s
    simp only [prism, cob, List.map_cons]
    rw [prism_sub, cob_sub', h4]
    rw [eq_sub_iff_add_eq] at h3 ⊢
    rw [← h3]
    abel

theorem prism_zero (G : List I → A) (s : List (I × I))
    (h : ∀ u, (∀ γ ∈ u, γ ∈ s.map Prod.fst ∨ γ ∈ s.map Prod.snd) → G u = 0) : prism G s = 0 := by
  induction s generalizing G with
  | nil => rfl
  | cons x s ih =>
    simp only [prism]
    rw [h _ ?_, ih (fun u => G (x.1 :: u)) ?_, sub_zero]
    · intro u hu
      refine h _ fun γ hγ => ?_
      simp only [List.mem_cons, List.map_cons] at hγ ⊢
      rcases hγ with rfl | hγ
      · exact Or.inl (Or.inl rfl)
      · rcases hu γ hγ with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr (Or.inr h')
    · intro γ hγ
      simp only [List.mem_cons, List.map_cons] at hγ ⊢
      rcases hγ with rfl | rfl | hγ
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hγ)

theorem prism_map (φ : J → I) (G : List J → A) (G' : List I → A) (h : ∀ u, G' (u.map φ) = G u)
    (s : List (J × J)) : prism G' (s.map fun p => (φ p.1, φ p.2)) = prism G s := by
  induction s generalizing G G' with
  | nil => rfl
  | cons x s ih =>
    simp only [List.map_cons, prism]
    rw [ih (fun u => G (x.1 :: u)) (fun u => G' (φ x.1 :: u)) (fun u => h (x.1 :: u)),
      ← h (x.1 :: x.2 :: s.map Prod.snd)]
    simp [List.map_map, Function.comp_def]

end

abbrev ev {T A : Type} [AddCommGroup A] (F : T → A) : (T →₀ ℤ) →ₗ[ℤ] A := Finsupp.linearCombination ℤ F

theorem lift_zero {T A : Type} [AddCommGroup A] (F : T → A) (D : T →₀ ℤ)
    (h : ∀ a : A, a ≠ 0 → ev (fun x => if F x = a then (1 : ℤ) else 0) D = 0) : ev F D = 0 := by
  have e : ev F D = ev (id : A → A) (Finsupp.mapDomain F D) :=
    (Finsupp.linearCombination_mapDomain ℤ (v' := (id : A → A)) F D).symm
  rw [e]
  show Finsupp.linearCombination ℤ id (Finsupp.mapDomain F D) = 0
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a = 0
  · simp [ha]
  · have h1 : Finsupp.mapDomain F D a = ev (fun x => if F x = a then (1 : ℤ) else 0) D := by
      show Finsupp.mapDomain F D a = Finsupp.linearCombination ℤ _ D
      rw [Finsupp.linearCombination_apply, Finsupp.mapDomain, Finsupp.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Finsupp.single_apply]
    simp only [h1, h a ha, zero_smul]

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def Good {d : ℕ} (σ : Fin d → X.Z) : Prop := (∀ i, (σ i).1 ∈ X.cone) ∧ ∀ i j, (σ i).2 = (σ j).2

theorem good_tr {d : ℕ} (σ : Fin d → X.Z) (g : GL (Fin N) K) : Good X (ArtinGalois.SmallTriangulationOrientation.tr X g σ) ↔ Good X σ := by
  simp only [Good, ArtinGalois.SmallTriangulationOrientation.tr, Setup.vertexAction₂, ArtinGaloisProofs.z6quo.act_cone_iff, smul_left_cancel_iff]

theorem small_tr {d : ℕ} (σ : Fin d → X.Z) (g : GL (Fin N) K) :
    ArtinGalois.SmallTriangulationOrientation.Small X (ArtinGalois.SmallTriangulationOrientation.tr X g σ) ↔ ArtinGalois.SmallTriangulationOrientation.Small X σ := by
  refine ⟨fun h i j v => ?_, fun h i j v => ?_⟩
  · have h1 := h i j (g.val *ᵥ v)
    simpa [ArtinGalois.SmallTriangulationOrientation.tr, ArtinGaloisProofs.ScaleFreeHadamard.scaleFreeLength_vact, Matrix.mulVec_mulVec, ← Units.val_mul] using h1
  · simpa [ArtinGalois.SmallTriangulationOrientation.tr, ArtinGaloisProofs.ScaleFreeHadamard.scaleFreeLength_vact] using h i j ((g⁻¹).val *ᵥ v)

theorem tag_tr {d : ℕ} (hd : 0 < d) (σ : Fin d → X.Z) (g : GL (Fin N) K) :
    X.tag (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = iK K N g • X.tag σ := by
  unfold Setup.tag; rw [dif_pos hd, dif_pos hd]; rfl

theorem inv_out {A : Type} (θ : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A)
    (hinv : ∀ γ t a, ∀ v ∈ X.U, θ (t.map (γ * ·)) (iK K N γ * a * v) = θ t a) (g : GL (Fin N) K)
    (l : List (GL (Fin N) K)) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : θ (l.map (g * ·)) (iK K N g • q).out = θ l q.out := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * q.out)
  have hq : iK K N g • q = (QuotientGroup.mk (iK K N g * q.out) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [hq, hu]
  exact hinv g l _ _ u.2

theorem no_span (hH : ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint) (hS : X.Std) {L L' : X.Z → GL (Fin N) K} (hL : IsLabelling₂ X L) (hL' : IsLabelling₂ X L')
    {d : ℕ} (σ : Fin d → X.Z) (hσ : Good X σ) (hsm : ArtinGalois.SmallTriangulationOrientation.Small X σ) (hsh : ∀ i, X.Short (1 / 2) (σ i))
    (l : List (GL (Fin N) K)) (hl : ∀ γ ∈ l, ∃ i, γ = L (σ i) ∨ γ = L' (σ i)) : ¬ ArtinSoluble.L.Op.Spans l := by
  intro hsp
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : l = [] := List.eq_nil_iff_forall_not_mem.2 fun γ hγ => by
      obtain ⟨i, -⟩ := hl γ hγ
      exact i.elim0
    subst h0
    exact ArtinGaloisProofs.StokesLabels.not_spans_nil X.pos hsp
  · let i₀ : Fin d := ⟨0, hd⟩
    let v : Fin (d + d) → Fin N → K :=
      Fin.append (fun j => col (L (σ j)) ⟨0, X.pos⟩) (fun j => col (L' (σ j)) ⟨0, X.pos⟩)
    have key : ∀ (M : X.Z → GL (Fin N) K), IsLabelling₂ X M → ∀ j : Fin d,
        Setup.InLat (σ i₀).2.out (col (M (σ j)) ⟨0, X.pos⟩) ∧
          X.scaleFreeLength (σ i₀) (col (M (σ j)) ⟨0, X.pos⟩) < 1 := by
      intro M hM j
      obtain ⟨_, hin, hmin⟩ := hM.2 (σ j) (hσ.1 j)
      obtain ⟨u, hu0, huin, hulen⟩ := hsh j
      have h1 := lt_of_le_of_lt (hmin u hu0 huin) hulen
      have h2 := hsm i₀ j (col (M (σ j)) ⟨0, X.pos⟩)
      refine ⟨?_, by linarith⟩
      rw [hσ.2 i₀ j]; exact hin
    have hv : ∀ j, Setup.InLat (σ i₀).2.out (v j) ∧ X.scaleFreeLength (σ i₀) (v j) < 1 := by
      intro j
      induction j using Fin.addCases with
      | left j => simp only [v, Fin.append_left]; exact key L hL j
      | right j => simp only [v, Fin.append_right]; exact key L' hL' j
    obtain ⟨x, hx0, hx⟩ := hH K N X (σ i₀) (d + d) v hS (hσ.1 i₀) (fun j => (hv j).1) (fun j => (hv j).2)
    refine hx0 (hsp x fun γ hγ i hi => ?_)
    obtain rfl : i = ⟨0, X.pos⟩ := Fin.ext hi
    obtain ⟨j, rfl | rfl⟩ := hl γ hγ
    · have h1 := hx (Fin.castAdd d j)
      simp only [v, Fin.append_left] at h1
      exact h1
    · have h1 := hx (Fin.natAdd d j)
      simp only [v, Fin.append_right] at h1
      exact h1

end
end ArtinGaloisProofs.IntegralChainIndependence
