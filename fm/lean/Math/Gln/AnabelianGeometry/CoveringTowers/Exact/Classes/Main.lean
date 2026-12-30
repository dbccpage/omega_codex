import Gln.AnabelianGeometry.CoveringTowers.Exact.Classes.Mass
import Gln.AnabelianGeometry.CoveringTowers.Exact.Fixed.Main
import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (ρ : FullRepresentation p g G)
  (Φ : Extension (SurfaceGroup p g) G)

theorem classStep : ClassStep ρ Φ := by
  intro hg hp hρ hΦ e a b he hab N _ hN
  have h : Setting ρ Φ := ⟨hg, hp, hρ, hΦ⟩
  obtain ⟨f, hf⟩ := exists_layerEquiv hρ
  obtain ⟨N₀, hle, hnormal, hopen, hW, hconj⟩ := Classes.exists_forall_conj_mem (e := e)
    (A := ρ.hom (Φ.proj e)) ((ContinuousMonoidHom.toContinuousMonoidHom f).comp (Layer.mk Φ.kernel))
    (f.surjective.comp (Layer.mk_surjective Φ.kernel))
    (fun x hx => Layer.mk_eq_one_iff.1 ((map_eq_one_iff f f.injective).1 hx))
    (fun x => hf e (Layer.mk _ x)) (by simpa using (he 1 one_pos).1) hN
  refine ⟨N₀, hle, hnormal, hopen, hW, fun N₁ _ hN₁ h₀ h₁ => ?_⟩
  refine Classes.classMass_pow_eq h (deepStep h) (fixedStep h) (irreducibleStep h) he hab hN₁ fun n hn => ?_
  obtain ⟨y, hy, hw⟩ := hconj n (h₀ hn)
  exact ⟨y, hy, h₁ hw, hw.2⟩

end MainClauses.AnabelianReciprocity.Tower.Exact
