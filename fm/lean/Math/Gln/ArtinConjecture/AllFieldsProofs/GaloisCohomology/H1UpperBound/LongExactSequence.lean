import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.ShortExactSequence
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1UpperBound
noncomputable section

theorem card_le_of_fibres {X Y Z : Type} [Finite X] [Finite Z] (f : X → Y) (hf : Function.Surjective f) (G : X → Z)
    (h : ∀ x1 x2, f x1 = f x2 → G x1 = G x2 → x1 = x2) : Nat.card X ≤ Nat.card Y * Nat.card Z := by
  haveI : Finite Y := Finite.of_surjective f hf
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective (fun x => (f x, G x))
    fun x1 x2 e => h x1 x2 (congrArg Prod.fst e) (congrArg Prod.snd e)

section Cls
variable {G M : Type} [Group G] [AddCommGroup M] {ρ : G → M →+ M} {H : Subgroup G}

theorem quot_eq_iff {C : Set (G → M)} {x y : C} :
    (Quot.mk (fun x y : C => ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x.1 - y.1)) x) = Quot.mk _ y ↔ ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x.1 - y.1) := by
  have eqv : Equivalence (fun x y : C => ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x.1 - y.1)) :=
    ⟨fun x => oneCoboundary_sub_refl x.1, fun h => oneCoboundary_sub_symm h, fun h1 h2 => oneCoboundary_sub_trans h1 h2⟩
  exact ⟨fun h => (eqv.eqvGen_iff).1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

end Cls

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {m : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}

theorem z1_redL {k j : ℕ} {h' : Γ p → Fin m → ZMod (p ^ (k + j))}
    (hz : ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R) H h') :
    ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H (fun g => redL k j (h' g)) where
  sm := by
    obtain ⟨N, hN⟩ := hz.sm
    exact ⟨N, fun a n hn => by simp only [hN a n hn]⟩
  cyc a ha b hb := by
    simp only
    rw [hz.cyc a ha b hb, redL_add, reduction_modPrimePowAction]

theorem oneCoboundary_reduction_sub {k j : ℕ} {x y : Γ p → Fin m → ZMod (p ^ (k + j))}
    (h : ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R) H (x - y)) :
    ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H ((fun g => redL k j (x g)) - fun g => redL k j (y g)) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨redL k j u, fun a ha => ?_⟩
  have e := hu a ha
  simp only [Pi.sub_apply] at e ⊢
  rw [← redL_sub, e, redL_sub, reduction_modPrimePowAction]

theorem exists_diff (hI : ArtinGalois.TateEulerIntegralRep.IntRep p H R) {k j : ℕ} {x y : Γ p → Fin m → ZMod (p ^ (k + j))}
    (hx : ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R) H x) (hy : ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R) H y)
    (hb : ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H ((fun g => redL k j (x g)) - fun g => redL k j (y g))) :
    ∃ f, ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p j H R) H f ∧ ∃ u, ∀ g ∈ H,
      x g - y g = zmodPowInclusionVec k j (f g) + (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R g u - u) := by
  obtain ⟨ub, hub⟩ := hb
  obtain ⟨u, rfl⟩ := redL_surj (p := p) (m := m) k j ub
  set ρ := ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R
  let e : Γ p → Fin m → ZMod (p ^ (k + j)) := fun g => x g - y g - (ρ g u - u)
  have he : ∀ g ∈ H, ∃ z, zmodPowInclusionVec k j z = e g := fun g hg => by
    apply redL_eq_zero
    have := hub g hg
    simp only [Pi.sub_apply] at this
    simp only [e, redL_sub, ρ, reduction_modPrimePowAction, this, sub_self]
  let f : Γ p → Fin m → ZMod (p ^ j) := fun g => if hg : g ∈ H then Classical.choose (he g hg) else 0
  have hf : ∀ g (hg : g ∈ H), zmodPowInclusionVec k j (f g) = e g := fun g hg => by
    simp only [f, dif_pos hg]; exact Classical.choose_spec (he g hg)
  refine ⟨f, ⟨?_, ?_⟩, u, fun g hg => ?_⟩
  · obtain ⟨N1, hN1⟩ := hx.sm
    obtain ⟨N2, hN2⟩ := hy.sm
    obtain ⟨N3, hN3⟩ := ArtinGaloisProofs.IntegralLimitGrowth.smooth_modPrimePowAction_of_intRep hI (k + j)
    have hU : IsOpen ((H : Set (Γ p)) ∩ (N1 : Set (Γ p)) ∩ (N2 : Set (Γ p)) ∩ (N3 : Set (Γ p))) :=
      ((hI.isOpen.inter N1.toOpenSubgroup.isOpen).inter N2.toOpenSubgroup.isOpen).inter N3.toOpenSubgroup.isOpen
    have h1U : (1 : Γ p) ∈ (H : Set (Γ p)) ∩ (N1 : Set (Γ p)) ∩ (N2 : Set (Γ p)) ∩ (N3 : Set (Γ p)) :=
      ⟨⟨⟨H.one_mem, N1.toOpenSubgroup.one_mem⟩, N2.toOpenSubgroup.one_mem⟩, N3.toOpenSubgroup.one_mem⟩
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1U
    refine ⟨N, fun a n hn => ?_⟩
    obtain ⟨⟨⟨nH, n1⟩, n2⟩, n3⟩ := hN hn
    by_cases ha : a ∈ H
    · have han : a * n ∈ H := H.mul_mem ha nH
      apply zmodPowInclusionVec_injective k j
      rw [hf _ han, hf _ ha]
      simp only [e, hN1 a n n1, hN2 a n n2, ρ, hN3 a n n3]
    · have han : a * n ∉ H := fun h => ha (by simpa using H.mul_mem h (H.inv_mem nH))
      simp only [f, dif_neg ha, dif_neg han]
  · intro a ha b hb
    apply zmodPowInclusionVec_injective k j
    rw [hf _ (H.mul_mem ha hb), zmodPowInclusionVec_add, ← modPrimePowAction_zmodPowInclusionVec, hf _ ha, hf _ hb]
    simp only [e, ρ, hx.cyc a ha b hb, hy.cyc a ha b hb, (ArtinGaloisProofs.IntegralLimitGrowth.isAct_modPrimePowAction_of_intRep hI (k + j)).mul a ha b hb u,
      map_sub]
    abel
  · rw [hf g hg]; simp only [e]; abel

theorem finLES_holds : FinLES p := by
  intro H m R hI k j hj
  let Q := Quot fun x y : {h | ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R) H h} =>
    ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R) H (x.1 - y.1)
  let I := Quot fun x y : imSet k j H R => ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H (x.1 - y.1)
  let Qj := Quot fun x y : {h | ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p j H R) H h} =>
    ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p j H R) H (x.1 - y.1)
  show Nat.card Q ≤ Nat.card Qj * Nat.card I
  haveI : Finite Qj := Nat.finite_of_card_ne_zero hj.ne'
  by_cases hQ : Finite Q
  swap
  · haveI : Infinite Q := not_finite_iff_infinite.mp hQ
    rw [Nat.card_eq_zero_of_infinite]; exact Nat.zero_le _
  let π : Q → I := Quot.map (fun x => ⟨fun g => redL k j (x.1 g), z1_redL x.2, x.1, x.2, oneCoboundary_sub_refl _⟩)
    (fun x y h => oneCoboundary_reduction_sub h)
  have hπ : Function.Surjective π := by
    intro q
    induction q using Quot.ind with
    | mk y =>
      obtain ⟨hy, h', hh', hb⟩ := y.2
      exact ⟨Quot.mk _ ⟨h', hh'⟩, Quot.sound (oneCoboundary_sub_symm hb)⟩
  let q0 : Q → Q := fun q => Function.surjInv hπ (π q)
  have hq0 : ∀ q, π (q0 q) = π q := fun q => Function.surjInv_eq hπ (π q)
  have hπmk : ∀ q : Q, π q = Quot.mk _ ⟨fun g => redL k j (q.out.1 g), z1_redL q.out.2, q.out.1, q.out.2,
      oneCoboundary_sub_refl _⟩ := fun q => by
    conv_lhs => rw [← Quot.out_eq q]
    rfl
  have hb : ∀ q : Q, ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H
      ((fun g => redL k j (q.out.1 g)) - fun g => redL k j ((q0 q).out.1 g)) := fun q => by
    have := hq0 q
    rw [hπmk, hπmk] at this
    exact oneCoboundary_sub_symm (quot_eq_iff.1 this)
  have hex := fun q : Q => exists_diff hI q.out.2 (q0 q).out.2 (hb q)
  let fch : Q → Γ p → Fin m → ZMod (p ^ j) := fun q => Classical.choose (hex q)
  have hfch : ∀ q, ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p j H R) H (fch q) := fun q => (Classical.choose_spec (hex q)).1
  let F : Q → Qj := fun q => Quot.mk _ ⟨fch q, hfch q⟩
  have hF : ∀ q, ∃ u, ∀ g ∈ H, q.out.1 g - (q0 q).out.1 g =
      zmodPowInclusionVec k j (fch q g) + (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R g u - u) :=
    fun q => (Classical.choose_spec (hex q)).2
  rw [mul_comm]
  refine card_le_of_fibres π hπ F fun q1 q2 e1 e2 => ?_
  have e0 : q0 q1 = q0 q2 := by simp only [q0, e1]
  obtain ⟨u1, hu1⟩ := hF q1
  obtain ⟨u2, hu2'⟩ := hF q2
  have hu2 : ∀ g ∈ H, q2.out.1 g - (q0 q1).out.1 g =
      zmodPowInclusionVec k j (fch q2 g) + (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R g u2 - u2) := by rw [e0]; exact hu2'
  obtain ⟨v, hv⟩ := quot_eq_iff.1 e2
  rw [← Quot.out_eq q1, ← Quot.out_eq q2]
  apply Quot.sound
  refine ⟨zmodPowInclusionVec k j v + u1 - u2, fun g hg => ?_⟩
  have a1 := hu1 g hg
  have a2 := hu2 g hg
  have a3 := hv g hg
  simp only [Pi.sub_apply] at a3 ⊢
  have : q1.out.1 g - q2.out.1 g = (q1.out.1 g - (q0 q1).out.1 g) - (q2.out.1 g - (q0 q1).out.1 g) := by abel
  have key : zmodPowInclusionVec k j (fch q1 g) = zmodPowInclusionVec k j (fch q2 g) +
      (zmodPowInclusionVec k j (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p j H R g v) - zmodPowInclusionVec k j v) := by
    rw [← zmodPowInclusionVec_sub, ← a3, zmodPowInclusionVec_sub]; abel
  rw [this, a1, a2, map_sub, map_add, modPrimePowAction_zmodPowInclusionVec, key]
  abel

end
end ArtinGaloisProofs.TorsionH1UpperBound
