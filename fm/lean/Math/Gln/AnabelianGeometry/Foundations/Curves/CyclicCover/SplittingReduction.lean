import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PRank.Cartier
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.CartierStable
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem cartier_mem_holo {p : ℕ} {k F : Type} [Field k] [IsAlgClosed k] [CharP k p] [Field F]
    [Algebra k F] (hp : p.Prime) (hF : IsFunField k F)
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p C) :
    ∀ ω ∈ holo k F, C ω ∈ holo k F := by
  intro ω hω
  have := (PadicSections.Z.cartier_properties.{0} p).2.2.2.2.2.2.1 k F hp hF C hC 0 ω (by
    rw [smul_zero]; exact hω)
  exact this

theorem BSplitG_main (h1 : BSplitA_PullHolo) (h2 : BSplitA_Eigen) (h3 : BSplitA_Indep) :
    CartierNewFormsSplitting := by
  intro p l k F E _ _ _ _ _ _ _ _ _ hp hl hlp hF hE c CF CE hCF hCE hpull gF gE hgF hgE
  set N := c.newHolo with hN
  have hNle : N ≤ holo k E := inf_le_left
  have hNnew : N ≤ c.newForms := inf_le_right
  have hstab : ∀ ω ∈ N, CE ω ∈ N := fun ω hω =>
    ⟨cartier_mem_holo hp hE CE hCE ω (hNle hω),
      BSplitC_stab hp hl hlp c CF CE hCE hpull ω (hNnew hω)⟩
  have hinj : ∀ θ θ' : KaehlerDifferential k F, pull E θ - pull E θ' ∈ c.newForms → θ = θ' := by
    intro θ θ' h
    rw [← map_sub] at h
    exact sub_eq_zero.1 (h3 p l k F E hp hl hlp hF hE c _ h)
  obtain ⟨hfinE, hdimE⟩ : FiniteDimensional k (holo k E) ∧ Module.finrank k (holo k E) = gE :=
    PadicSections.V.holomorphicForms_dim_eq_genus_algClosed k E hE gE hgE
  obtain ⟨hfinF, hdimF⟩ : FiniteDimensional k (holo k F) ∧ Module.finrank k (holo k F) = gF :=
    PadicSections.V.holomorphicForms_dim_eq_genus_algClosed k F hF gF hgF
  have hfinN : FiniteDimensional k N := Submodule.finiteDimensional_of_le hNle
  let pk : KaehlerDifferential k F →ₗ[k] KaehlerDifferential k E :=
    (pull (k := k) (F := F) E).restrictScalars k
  have hpk : ∀ θ, pk θ = pull E θ := fun θ => rfl
  have pk_injective_of_dec_inf_le : Function.Injective pk := by
    intro θ θ' h
    apply hinj
    rw [← hpk, ← hpk, h, sub_self]
    exact Submodule.zero_mem _
  have hsup : (holo k F).map pk ⊔ N = holo k E := by
    refine le_antisymm (sup_le ?_ hNle) ?_
    · rintro _ ⟨η, hη, rfl⟩
      exact (h1 p l k F E hp hl hlp hF hE c η).2 hη
    · intro ω hω
      obtain ⟨θ, hθ, hν⟩ := h2 p l k F E hp hl hlp hF hE c ω hω
      have hθF := (h1 p l k F E hp hl hlp hF hE c θ).1 hθ
      have e : pk θ + (ω - pull E θ) = ω := by rw [hpk]; exact add_sub_cancel _ _
      rw [← e]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hθF) ⟨sub_mem hω hθ, hν⟩
  have hinf : (holo k F).map pk ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨θ, -, rfl⟩, hxN⟩
    have := h3 p l k F E hp hl hlp hF hE c θ (hNnew hxN)
    rw [Submodule.mem_bot, hpk, this, map_zero]
  have hfinM : FiniteDimensional k ((holo k F).map pk) :=
    Submodule.finiteDimensional_of_le (hsup ▸ le_sup_left)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq ((holo k F).map pk) N
  rw [hsup, hinf, finrank_bot, add_zero, hdimE,
    ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective pk pk_injective_of_dec_inf_le (holo k F)), hdimF] at hdim
  refine ⟨hstab, hfinN, by omega, ?_⟩
  let Φ : cFix k F CF (holo k F) × cFix k E CE N → cFix k E CE (holo k E) := fun x =>
    ⟨pull E x.1.1 + x.2.1, add_mem ((h1 p l k F E hp hl hlp hF hE c _).2 x.1.2.1) (hNle x.2.2.1),
      by rw [map_add, hpull, x.1.2.2, x.2.2.2]⟩
  have hΦi : Function.Injective Φ := by
    rintro ⟨⟨a, ha⟩, ⟨n, hn⟩⟩ ⟨⟨a', ha'⟩, ⟨n', hn'⟩⟩ h
    have h' : pull E a + n = pull E a' + n' := congrArg Subtype.val h
    have haa : a = a' := hinj a a' (by
      rw [show pull E a - pull E a' = n' - n by
        rw [sub_eq_sub_iff_add_eq_add, h', add_comm]]
      exact sub_mem (hNnew hn'.1) (hNnew hn.1))
    subst haa
    have hnn : n = n' := add_left_cancel h'
    subst hnn
    rfl
  have hΦs : Function.Surjective Φ := by
    rintro ⟨ω, hωH, hωC⟩
    obtain ⟨θ, hθ, hν⟩ := h2 p l k F E hp hl hlp hF hE c ω hωH
    have hθF := (h1 p l k F E hp hl hlp hF hE c θ).1 hθ
    obtain ⟨ν, hνd⟩ : ∃ ν, ν = ω - pull E θ := ⟨_, rfl⟩
    have hνN : ν ∈ N := hνd ▸ ⟨sub_mem hωH hθ, hν⟩
    have hCν := hstab ν hνN
    have hω : pull E θ + ν = ω := by rw [hνd]; exact add_sub_cancel _ _
    have eq : pull E (CF θ) + CE ν = pull E θ + ν := by
      rw [← hpull, ← map_add, hω, hωC]
    have hθfix : CF θ = θ := hinj _ _ (by
      rw [show pull E (CF θ) - pull E θ = ν - CE ν by
        rw [sub_eq_sub_iff_add_eq_add, eq, add_comm]]
      exact sub_mem (hNnew hνN) (hNnew hCν))
    have hνfix : CE ν = ν := by
      rw [hθfix] at eq; exact add_left_cancel eq
    exact ⟨(⟨θ, hθF, hθfix⟩, ⟨ν, hνN, hνfix⟩), Subtype.ext hω⟩
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective Φ ⟨hΦi, hΦs⟩).symm

end G
end PadicSections
