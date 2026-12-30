import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FaithfulAction
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FiniteAutomorphismOrder

namespace PadicSections
namespace G

theorem ProLAutomorphismOrder.iter {G : Type} [Group G] (N : Subgroup G) [N.Normal] (σ : G ≃* G)
    (φ : MulAut (G ⧸ N)) (hφ : ∀ g : G, φ (g : G ⧸ N) = ((σ g : G) : G ⧸ N)) :
    ∀ n : ℕ, ∀ g : G, (φ ^ n) (g : G ⧸ N) = ((σ^[n] g : G) : G ⧸ N) := by
  intro n
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    rw [pow_succ, MulAut.mul_apply, hφ, ih, Function.iterate_succ_apply]

theorem cgAutOrd_holds (l : ℕ) : AutPrimePowerOrderOnFiniteQuotients l := by
  intro G _ _ _ _ _ hl hP σ _ hχ N hNn hNo hNσ
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨k, hk⟩ := hP N hNn hNo
  have hidx : N.index ≠ 0 := by rw [hk]; exact pow_ne_zero _ hl.ne_zero
  have : N.FiniteIndex := ⟨hidx⟩
  have hQ : IsPGroup l (G ⧸ N) := IsPGroup.of_card (n := k) hk
  let f : G ⧸ N →* G ⧸ N := QuotientGroup.map N N σ.toMonoidHom hNσ
  have hf : ∀ g : G, f (g : G ⧸ N) = ((σ g : G) : G ⧸ N) := fun g => rfl
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨((σ.symm g : G) : G ⧸ N), by rw [hf]; simp⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  let φ : MulAut (G ⧸ N) := MulEquiv.ofBijective f ⟨hinj, hsurj⟩
  have hφ : ∀ g : G, φ (g : G ⧸ N) = ((σ g : G) : G ⧸ N) := fun g => rfl
  have hmem : φ ∈ CharacterFixingAutomorphisms.A l (G ⧸ N) := by
    intro χ x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hφ]
    let ψ0 : (⊤ : Subgroup G) →* Multiplicative (ZMod l) :=
      (χ.comp (QuotientGroup.mk' N)).comp (⊤ : Subgroup G).subtype
    have hopen : IsOpen ((ψ0.ker : Subgroup (⊤ : Subgroup G)) : Set (⊤ : Subgroup G)) := by
      apply Subgroup.isOpen_mono (H₁ := N.comap (⊤ : Subgroup G).subtype)
      · intro z hz
        simp only [Subgroup.mem_comap, Subgroup.coe_subtype] at hz
        simp [ψ0, MonoidHom.mem_ker, (QuotientGroup.eq_one_iff _).mpr hz]
      · exact hNo.preimage continuous_subtype_val
    exact hχ ⟨ψ0, hopen⟩ g
  obtain ⟨a, ha⟩ := (IsPGroup.iff_orderOf.mp (CharacterFixingAutomorphisms.pgroup hQ)) ⟨φ, hmem⟩
  refine ⟨a, fun g => ?_⟩
  have h1 : φ ^ (l ^ a) = 1 := by
    have := pow_orderOf_eq_one (⟨φ, hmem⟩ : CharacterFixingAutomorphisms.A l (G ⧸ N))
    rw [ha] at this
    exact congrArg Subtype.val this
  have h2 := ProLAutomorphismOrder.iter N σ φ hφ (l ^ a) g
  rw [h1, MulAut.one_apply] at h2
  exact (QuotientGroup.eq).mp h2.symm

end G
end PadicSections
