import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.IntertwiningSteps

noncomputable section

namespace PadicSections
namespace G
namespace CompatiblePairsIso

variable {G E E' : Type} [Group G] [Group E] [Group E'] [TopologicalSpace E] [TopologicalSpace E']

private lemma uniq (π : E →* G) (π' : E' →* G) (be0 : π.ker ≃ₜ* π'.ker)
    (hz : ∀ z : π'.ker, (∀ y : π'.ker, z * y = y * z) → z = 1) (e : E) (a b : E')
    (ha : π' a = π e) (hb : π' b = π e) (hca : Nf0SL2.IntertwinesConjugation₂ π π' be0 e a)
    (hcb : Nf0SL2.IntertwinesConjugation₂ π π' be0 e b) : a = b := by
  have hk : b⁻¹ * a ∈ π'.ker := by simp [MonoidHom.mem_ker, ha, hb]
  have hc := hz ⟨b⁻¹ * a, hk⟩ ?_
  · have h1 : b⁻¹ * a = 1 := congrArg Subtype.val hc
    exact (inv_mul_eq_one.mp h1).symm
  · intro y
    obtain ⟨x, rfl⟩ := be0.surjective y
    have hn : e * (x : E) * e⁻¹ ∈ π.ker := π.normal_ker.conj_mem _ x.2 e
    have ea := hca x ⟨_, hn⟩ rfl
    have eb := hcb x ⟨_, hn⟩ rfl
    have hab : a * (be0 x : E') * a⁻¹ = b * (be0 x : E') * b⁻¹ := ea.symm.trans eb
    apply Subtype.ext
    show b⁻¹ * a * (be0 x : E') = (be0 x : E') * (b⁻¹ * a)
    rw [show b⁻¹ * a * (be0 x : E') = b⁻¹ * (a * (be0 x : E') * a⁻¹) * a by group, hab]
    group

private lemma compatible_mul (π : E →* G) (π' : E' →* G) (be0 : π.ker ≃ₜ* π'.ker) (e1 e2 : E) (a1 a2 : E')
    (h1 : Nf0SL2.IntertwinesConjugation₂ π π' be0 e1 a1) (h2 : Nf0SL2.IntertwinesConjugation₂ π π' be0 e2 a2) :
    Nf0SL2.IntertwinesConjugation₂ π π' be0 (e1 * e2) (a1 * a2) := by
  intro x y hy
  have hn : e2 * (x : E) * e2⁻¹ ∈ π.ker := π.normal_ker.conj_mem _ x.2 e2
  have k2 := h2 x ⟨_, hn⟩ rfl
  have k1 := h1 ⟨_, hn⟩ y (by rw [hy]; show _ = e1 * (e2 * (x : E) * e2⁻¹) * e1⁻¹; group)
  rw [k1, k2]; group

private lemma compatible_ker (π : E →* G) (π' : E' →* G) (be0 : π.ker ≃ₜ* π'.ker) (x0 : π.ker) :
    Nf0SL2.IntertwinesConjugation₂ π π' be0 (x0 : E) (be0 x0 : E') := by
  intro x y hy
  have : y = x0 * x * x0⁻¹ := Subtype.ext (by simpa using hy)
  subst this
  simp [map_mul, map_inv]

end CompatiblePairsIso

theorem compatible_iso_holds : Nf0SL2.Iso := by
  intro G _ _ _ _ _ _ E _ _ _ _ _ _ E' _ _ _ _ _ _ π π' h1 h2 h3 h4 be0 hex hz
  choose f hfπ hfc using hex
  have hu := CompatiblePairsIso.uniq π π' be0 hz
  have fmul : ∀ a b, f (a * b) = f a * f b := fun a b =>
    hu (a * b) _ _ (hfπ _) (by simp [hfπ]) (hfc _)
      (CompatiblePairsIso.compatible_mul π π' be0 a b _ _ (hfc a) (hfc b))
  have fker : ∀ x : π.ker, f x = be0 x := fun x =>
    hu x _ _ (hfπ _) (by rw [(MonoidHom.mem_ker).mp (be0 x).2, (MonoidHom.mem_ker).mp x.2])
      (hfc _) (CompatiblePairsIso.compatible_ker π π' be0 x)
  let F : E →* E' := MonoidHom.mk' f fmul
  have hF : ∀ e, F e = f e := fun _ => rfl
  have inj : Function.Injective F := by
    refine (injective_iff_map_eq_one F).mpr fun e he => ?_
    have hk : e ∈ π.ker := by
      rw [MonoidHom.mem_ker, ← hfπ e, ← hF, he, map_one]
    have h0 := fker ⟨e, hk⟩
    rw [← hF, he] at h0
    have h00 : be0 ⟨e, hk⟩ = 1 := Subtype.ext h0.symm
    have : (⟨e, hk⟩ : π.ker) = 1 := by simpa using h00
    exact congrArg Subtype.val this
  have surj : Function.Surjective F := by
    intro e'
    obtain ⟨e, he⟩ := h2 (π' e')
    have hk : e'⁻¹ * f e ∈ π'.ker := by simp [MonoidHom.mem_ker, hfπ, he]
    refine ⟨e * ((be0.symm ⟨_, hk⟩ : π.ker) : E)⁻¹, ?_⟩
    rw [map_mul, map_inv, hF, hF, fker, ContinuousMulEquiv.apply_symm_apply]
    show f e * (e'⁻¹ * f e)⁻¹ = e'
    group
  have hcont : Continuous F := by
    let Γ : Set (E × E') := {p | π' p.2 = π p.1 ∧ ∀ x : π.ker,
      ((be0 ⟨p.1 * (x : E) * p.1⁻¹, π.normal_ker.conj_mem _ x.2 p.1⟩ : π'.ker) : E') =
        p.2 * (be0 x : E') * p.2⁻¹}
    have hΓc : IsClosed Γ := by
      have hA : IsClosed {p : E × E' | π' p.2 = π p.1} :=
        isClosed_eq (h3.comp continuous_snd) (h1.comp continuous_fst)
      have hB : IsClosed (⋂ x : π.ker, {p : E × E' |
          ((be0 ⟨p.1 * (x : E) * p.1⁻¹, π.normal_ker.conj_mem _ x.2 p.1⟩ : π'.ker) : E') =
            p.2 * (be0 x : E') * p.2⁻¹}) := by
        refine isClosed_iInter fun x => isClosed_eq ?_ ?_
        · exact continuous_subtype_val.comp (be0.continuous.comp
            (Continuous.subtype_mk (by fun_prop) _))
        · fun_prop
      have hEq : Γ = {p : E × E' | π' p.2 = π p.1} ∩ ⋂ x : π.ker, {p : E × E' |
          ((be0 ⟨p.1 * (x : E) * p.1⁻¹, π.normal_ker.conj_mem _ x.2 p.1⟩ : π'.ker) : E') =
            p.2 * (be0 x : E') * p.2⁻¹} := by
        ext p; simp only [Γ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rw [hEq]; exact hA.inter hB
    have hΓ : ∀ p : E × E', p ∈ Γ ↔ p.2 = f p.1 := by
      intro p
      constructor
      · rintro ⟨hp1, hp2⟩
        refine hu p.1 _ _ hp1 (hfπ _) ?_ (hfc _)
        intro x y hy
        have : y = ⟨p.1 * (x : E) * p.1⁻¹, π.normal_ker.conj_mem _ x.2 p.1⟩ := Subtype.ext hy
        subst this
        exact hp2 x
      · intro hp
        obtain ⟨a, b⟩ := p
        simp only at hp
        subst hp
        exact ⟨hfπ a, fun x => hfc a x _ rfl⟩
    rw [continuous_iff_isClosed]
    intro C hC
    have : F ⁻¹' C = Prod.fst '' (Γ ∩ Set.univ ×ˢ C) := by
      ext e
      constructor
      · intro he
        exact ⟨(e, f e), ⟨(hΓ _).mpr rfl, trivial, he⟩, rfl⟩
      · rintro ⟨p, ⟨hp, -, hpC⟩, rfl⟩
        show f p.1 ∈ C
        rw [← (hΓ p).mp hp]; exact hpC
    rw [this]
    exact isClosedMap_fst_of_compactSpace _ (hΓc.inter (isClosed_univ.prod hC))
  let eqv : E ≃* E' := MulEquiv.ofBijective F ⟨inj, surj⟩
  have hce : Continuous eqv := hcont
  refine ⟨{ eqv with
    continuous_toFun := hce
    continuous_invFun := hce.continuous_symm_of_equiv_compact_to_t2 (f := eqv.toEquiv) }, ?_, ?_⟩
  · intro e; exact hfπ e
  · intro x; exact fker x

end G
end PadicSections
