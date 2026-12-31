import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.ResidualCase
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.LimitProperties
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.Injectivity
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bounds
namespace ArtinSoluble.R.Pair
open DiscreteCohomology Setting Lift Local
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {A : Type} [CommRing A] {𝔫 : Ideal A} {T : D.Tower} {lam : ℤ_[p]ˣ}
  (C : Pair (D.frame T.n lam) 𝔫) (hp : (p : A) ∈ 𝔫) (hk : ∀ a : A ⧸ 𝔫, ¬ IsUnit a → IsNilpotent a)
include hp hk

theorem acyclicY (t : Bool) {m : ℕ} (E : Type) [AddCommGroup E] [Module A E] (hE : Kills (𝔫 ^ m) E) :
    ((C.Y t).tensor E).Acyclic T.dir := by
  refine (C.goodY t).acyclic hp (Cplx.botDies_of_infl (lam := lam) fun B hB z => ?_) E hE
  obtain ⟨B₁, l₁, e₁, x, y, h⟩ := loc_onto (C.truthY t) hp hB z
  obtain ⟨B₂, l₂, -, k, r⟩ := (C.modP_tensor_X hp).infl_onto
    (C.acyclic hp hk _ ((kills_quot 𝔫).anti (pow_one 𝔫).le)) e₁.bot x
  refine ⟨B₂, l₁.trans l₂, _, _, Sys.res _ l₂ y, r.map ((C.loc t).tensor _), ?_⟩
  rw [Sys.Hom.app_res, Sys.Hom.app_res, ← Sys.res_res _ l₁ l₂, ← map_sub, h]; rfl

omit hk in
theorem loc_injective (t : Bool) : Function.Injective (((C.loc t).tensor (A ⧸ 𝔫)).z0.lim T.dir) := by
  have hX := C.modP_tensor_X hp
  have hY := C.modP_tensor_Y hp t
  obtain ⟨TX, ⟨TY⟩⟩ : ∃ TX, Nonempty (LocalTruth (k := A ⧸ 𝔫) _ t ((C.loc t).tensor (A ⧸ 𝔫)) TX) := ⟨_, ⟨C.truthY t⟩⟩
  generalize (C.loc t).tensor (A ⧸ 𝔫) = f at *
  generalize C.X.tensor (A ⧸ 𝔫) = X, (C.Y t).tensor (A ⧸ 𝔫) = Y at *
  refine Sys.Hom.lim_injective _ fun L => (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (by_contra fun x0 => ?_)
  obtain ⟨B, hB⟩ : ∃ B : D.Adm T.n, L.L.HasBottom T.n B.L := L.adm.elim fun B h => ⟨⟨B, B, h.bottom.hasBottom⟩, h⟩
  have l : B ≤ L := hB.le
  obtain ⟨a, ⟨a1, a2⟩, a0, inv⟩ := Bounds.exists_fixed (ρ := X.C0.ρ L) (L := L.L) (hX.tors0 L) B.L
    (LinearMap.ker (X.d0.app L) ⊓ LinearMap.ker (f.f0.app L)) (by simp +contextual [Sys.Hom.app_ρ])
    ⟨x.2, congrArg Subtype.val hx⟩ x0 fun g hg => hX.fix0 L g hg _
  obtain ⟨b, rfl⟩ := hX.desc0.inv l hB a inv
  let z : X.d0.ker.obj B := ⟨b, hX.desc1.inj l hB (by rwa [map_zero, ← Sys.Hom.app_res])⟩
  have e : f.z0.app B z = 0 := Subtype.ext (show f.f0.app B b = 0 from hY.desc0.inj l hB (by rwa [map_zero, ← Sys.Hom.app_res]))
  obtain ⟨v, hv⟩ := Setting.Strict.nonempty D t
  have := (TX.t0.null_iff (B := B) hB.bottom.hasBottom z).2 fun _ _ => by rw [← TY.loc0 (B := B) hB.bottom.hasBottom z v hv, e, map_zero]; rfl
  exact a0 (by rw [show b = 0 from congrArg Subtype.val this, map_zero])

theorem exists_retractions (hl : lam ≠ -1) (h𝔫 : 𝔫 ≠ ⊤) (t : Bool) (m : ℕ) :
    Nonempty (Retractions (D.strictAt t) 𝔫 (𝔫 ^ (m + 1)) (C.X.act T.dir) ((C.Y t).act T.dir) ((C.loc t).fn T.dir)) := by
  obtain ⟨e, B₀, h₀, F⟩ := (C.iota hp).exists_full hk
  have c := core (C.truthY t) (C.modP_tensor_X hp) (C.modP_tensor_Y hp t) (C.acyclic hp hk _ ((kills_quot 𝔫).anti (pow_one 𝔫).le))
    hl h𝔫 (C.iota hp) (fun B h z r => (C.iota_rel hp).2 ⟨z, r, fun _ _ _ => rfl⟩) h₀ F
  have eX := fun m => C.X.fn_isExact T.dir (J := 𝔫 ^ (m + 1)) 𝔫 C.goodX.g0.flat C.goodX.g1.flat C.goodX.g2.flat
    (C.acyclic hp hk)
  have eY := (C.Y t).fn_isExact T.dir (J := 𝔫 ^ (m + 1)) 𝔫 (C.goodY t).g0.flat (C.goodY t).g1.flat (C.goodY t).g2.flat
    (C.acyclicY hp hk t)
  have sm : ∀ {X : Cplx A D.GK (D.Adm T.n)}, X.Good (D.frame T.n lam) 𝔫 → ∀ (E : Type) [AddCommGroup E] [Module A E] x,
      ∃ L : D.Layer, x ∈ Z0 ((X.tensor E).ρV T.dir) L.U := by
    intro X hX E _ _ x
    obtain ⟨L, hL, x, rfl⟩ := Sys.exists_of _ x
    refine ⟨L.L, fun g hg => (Sys.limρ_of _ hL g x).trans (congrArg _ (Subtype.ext ?_))⟩
    change (X.C0.ρ L g).rTensor E x.1 = x.1
    rw [show X.C0.ρ L g = LinearMap.id from LinearMap.ext (hX.g0.fix L g hg), LinearMap.rTensor_id_apply]
  obtain ⟨Φ, -⟩ := Fn.exists_frame eX e.symm
  exact Core.retractions c (Setting.Strict.subset D t) (side_stable D t) hp m.succ_ne_zero (eX m) eY
    (fun E _ _ => Sys.Hom.lim_ρ _) (Φ.injective hk m.succ_ne_zero (eX m) eY _ (C.loc_injective hp t)) (sm (C.goodY t)) (exists_trivialOn Φ _ _ (sm C.goodX _))

end ArtinSoluble.R.Pair
