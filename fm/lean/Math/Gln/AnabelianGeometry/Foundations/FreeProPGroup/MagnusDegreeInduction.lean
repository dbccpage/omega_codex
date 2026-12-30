import Gln.AnabelianGeometry.Foundations.FreeProPGroup.FreenessStatements

namespace PadicSections
namespace U

open LemD

theorem FreeProPInduction.inD_zero (p : ℕ) (X : Type) (v : FreeGroup X) : LemD.InD (ZMod p) 0 v := by
  have h : (1 : LemD.Trunc (ZMod p) X 0) = 0 := by
    have := RingQuot.mkAlgHom_rel (ZMod p) (s := LemD.Rel (ZMod p) X 0)
      (x := 1) (y := 0) ⟨[], le_refl _, by simp, rfl⟩
    simpa using this
  have hs : Subsingleton (LemD.Trunc (ZMod p) X 0) := subsingleton_of_zero_eq_one h.symm
  exact Subsingleton.elim _ _

theorem FreeProPInduction.inD_one (p : ℕ) (X : Type) (n : ℕ) : LemD.InD (ZMod p) n (1 : FreeGroup X) := by
  simp [LemD.InD]

theorem FreeProPInduction.mono_le (hM : FreeStages.Mono) (p : ℕ) [Fact p.Prime] (X : Type)
    (v : FreeGroup X) (d k : ℕ) (h : LemD.InD (ZMod p) (d + k) v) : LemD.InD (ZMod p) d v := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (hM p X (d + k) v (by simpa [Nat.add_assoc] using h))

end U
end PadicSections

namespace PadicSections
namespace U

open LemD

theorem FreeProPInduction.iInf_open {F : Type} [Group F] [TopologicalSpace F] {ι : Type} [Finite ι]
    (U : ι → Subgroup F) (h : ∀ i, IsOpen (U i : Set F)) : IsOpen ((⨅ i, U i : Subgroup F) : Set F) := by
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite h

theorem FreeProPInduction.claim (hF : LemD.Free) (hD : LemD.Stmt) (hM : FreeStages.Mono)
    (hL : FreeStages.Letter) (hI : FreeStages.DegInv) (p : ℕ) [Fact p.Prime] (F : Type) [Group F]
    [TopologicalSpace F] (ι : FreeGroup Bool →* F) (Nd : Subgroup (FreeGroup Bool) → Prop)
    (hT : FreeStages.IsTree p ι Nd) (n : ℕ) :
    ∀ Ψ, Nd Ψ → ∀ (X : Type) [Fintype X] (e : FreeGroup X →* FreeGroup Bool),
      Function.Injective e → e.range = Ψ →
      ∃ U : Subgroup F, IsOpen (U : Set F) ∧ ∀ v, ι (e v) ∈ U → LemD.InD (ZMod p) n v := by
  induction n with
  | zero =>
    intro Ψ _ X _ e _ _
    exact ⟨⊤, isOpen_univ, fun v _ => FreeProPInduction.inD_zero p X v⟩
  | succ n ih =>
    intro Ψ hΨ X _ e he hr
    obtain ⟨X', _, _, e', he', hr', ⟨U0, hU0o, hU0⟩, hch⟩ := hT.2 Ψ hΨ
    have hchild : ∀ x₁ : X', ∃ U : Subgroup F, IsOpen (U : Set F) ∧
        ∀ v, ι (e' (LemD.psi p x₁ v)) ∈ U → LemD.InD (ZMod p) n v := by
      intro x₁
      obtain ⟨hinj, hrng⟩ := hF p X' x₁
      have := ih ((LemD.H p x₁).map e') (hch x₁) (LemD.Y p x₁) (e'.comp (LemD.psi p x₁))
        (he'.comp hinj) (by rw [MonoidHom.range_comp, hrng])
      simpa using this
    choose U1 hU1o hU1 using hchild
    refine ⟨U0 ⊓ ⨅ x₁, U1 x₁, (hU0o.inter (FreeProPInduction.iInf_open U1 hU1o)), ?_⟩
    have key : ∀ v' : FreeGroup X', ι (e' v') ∈ U0 ⊓ ⨅ x₁, U1 x₁ → LemD.InD (ZMod p) (n + 1) v' := by
      intro v' hv'
      have hv0 : ι (e' v') ∈ U0 := (Subgroup.mem_inf.mp hv').1
      have hv1 : ∀ x₁, ι (e' v') ∈ U1 x₁ := fun x₁ => Subgroup.mem_iInf.mp (Subgroup.mem_inf.mp hv').2 x₁
      by_contra hn
      have hex : ∃ m, ¬ LemD.InD (ZMod p) m v' := ⟨n + 1, hn⟩
      classical
      have hmspec0 : ¬ LemD.InD (ZMod p) (Nat.find hex) v' := Nat.find_spec hex
      have hmle : Nat.find hex ≤ n + 1 := Nat.find_min' hex hn
      have hmpos : Nat.find hex ≠ 0 := by
        intro h0; rw [h0] at hmspec0; exact hmspec0 (FreeProPInduction.inD_zero p X' v')
      obtain ⟨d, hmd⟩ : ∃ d, Nat.find hex = d + 1 := ⟨Nat.find hex - 1, by omega⟩
      have hmspec : ¬ LemD.InD (ZMod p) (d + 1) v' := hmd ▸ hmspec0
      have hd : LemD.InD (ZMod p) d v' := by
        have := Nat.find_min hex (show d < Nat.find hex by omega)
        simpa using this
      have hne : v' ≠ 1 := by
        rintro rfl; exact hmspec (FreeProPInduction.inD_one p X' _)
      obtain ⟨x₁, hx₁⟩ := hL p X' (d + 1) v' hmspec
      obtain ⟨_, ⟨v₀, hv₀⟩, hall⟩ := hD p X' x₁ v' d hne (hU0 v' hv0) hd hmspec hx₁
      have h1 : LemD.InD (ZMod p) n v₀ := hU1 x₁ v₀ (by rw [hv₀]; exact hv1 x₁)
      have h2 : LemD.InD (ZMod p) d v₀ :=
        FreeProPInduction.mono_le hM p _ v₀ d (n - d) (by rw [show d + (n - d) = n by omega]; exact h1)
      exact hall v₀ hv₀ h2
    intro v hv
    have hmem : e v ∈ e'.range := by rw [hr', ← hr]; exact ⟨v, rfl⟩
    obtain ⟨v', hv'⟩ := hmem
    exact hI p (FreeGroup Bool) X' X e' e he' he (by rw [hr, hr']) (n + 1) v' v hv'
      (key v' (by rw [hv']; exact hv))

theorem FreeProPInduction.magnus_degree_induction (hF : LemD.Free) (hD : LemD.Stmt) (hM : FreeStages.Mono)
    (hL : FreeStages.Letter) (hI : FreeStages.DegInv) : FreeStages.TreeDepthOpenSubgroup := by
  intro p _ F _ _ _ ι Nd hT n
  exact FreeProPInduction.claim hF hD hM hL hI p F ι Nd hT n ⊤ hT.1 Bool (MonoidHom.id _)
    Function.injective_id (MonoidHom.range_eq_top.mpr Function.surjective_id)

end U
end PadicSections
