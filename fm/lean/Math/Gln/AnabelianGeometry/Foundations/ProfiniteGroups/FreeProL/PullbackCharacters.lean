import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Statement

namespace PadicSections
namespace G

def characterComap (l : ℕ) {G F : Type} [Group G] [TopologicalSpace G] [Group F]
    (π : F →* G) (H : Subgroup G) (f : CgChar l H) : H.comap π →* Multiplicative (ZMod l) :=
  f.1.comp (π.subgroupComap H)

theorem characterComap_injective (l : ℕ) {G F : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group F] (π : F →* G) (hπ : Dense (Set.range π))
    (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    Function.Injective (characterComap l π H) := by
  intro f₁ f₂ hf
  apply Subtype.ext
  ext h
  set N : Subgroup H := f₁.1.ker ⊓ f₂.1.ker with hN
  have hNo : IsOpen ((N : Subgroup H) : Set H) := f₁.2.inter f₂.2
  have hU : IsOpen ((Subtype.val : H → G) '' ((fun n => h * n) '' (N : Set H))) := by
    apply hH.isOpenEmbedding_subtypeVal.isOpenMap
    exact (Homeomorph.mulLeft h).isOpenMap _ hNo
  have hne : ((Subtype.val : H → G) '' ((fun n => h * n) '' (N : Set H))).Nonempty :=
    ⟨h.1, h, ⟨1, N.one_mem, mul_one h⟩, rfl⟩
  obtain ⟨x, ⟨y, ⟨n, hn, rfl⟩, rfl⟩, w, hw⟩ := hπ.inter_open_nonempty _ hU hne
  have hk : w ∈ H.comap π := by rw [Subgroup.mem_comap, hw]; exact (h * n).2
  have e := DFunLike.congr_fun hf ⟨w, hk⟩
  have hwy : (π.subgroupComap H) ⟨w, hk⟩ = h * n := Subtype.ext hw
  simp only [characterComap, MonoidHom.comp_apply, hwy, map_mul] at e
  have h1 : f₁.1 n = 1 := (Subgroup.mem_inf.1 hn).1
  have h2 : f₂.1 n = 1 := (Subgroup.mem_inf.1 hn).2
  simpa [h1, h2] using e

theorem cgA1Lift_holds : ComapCharacterKerFromOpen := by
  intro l G F _ _ _ _ π hπ H hH _ hc χ
  have hbij := (characterComap_injective l π hπ H hH).bijective_of_nat_card_le hc
  obtain ⟨f, hf⟩ := hbij.2 χ
  refine ⟨f.1.ker.map H.subtype, ?_, ?_⟩
  · exact hH.isOpenEmbedding_subtypeVal.isOpenMap _ f.2
  · ext w
    constructor
    · rintro ⟨h, hh, hw⟩
      have hk : w ∈ H.comap π := by rw [Subgroup.mem_comap, ← hw]; exact h.2
      refine ⟨⟨w, hk⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, ← hf]
      have : (π.subgroupComap H) ⟨w, hk⟩ = h := Subtype.ext hw.symm
      rw [SetLike.mem_coe, MonoidHom.mem_ker] at hh
      simpa [characterComap, this] using hh
    · rintro ⟨k, hk, rfl⟩
      refine ⟨π.subgroupComap H k, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, ← hf] at hk
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simpa [characterComap] using hk

end G
end PadicSections
