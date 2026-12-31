import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.ArtinFormalism
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzMeasureFieldExtension
open ArtinSoluble ArtinSoluble.Z Pointwise

variable {p : ℕ} [Fact p.Prime] {B : Base p} {π π₁ π' π₁' : Form} {S : Set QPlace} {a : GQ}
  {G G₁ : Subgroup GQ}

def cG (a : GQ) (G : Subgroup GQ) : Subgroup GQ := G.map (MulAut.conj a).toMonoidHom

theorem mem_cG (a : GQ) (G : Subgroup GQ) (g : GQ) : a * g * a⁻¹ ∈ cG a G ↔ g ∈ G :=
  Subgroup.mem_map_iff_mem (f := (MulAut.conj a).toMonoidHom) (MulAut.conj a).injective

theorem relIndex_cG (a : GQ) (G₁ G : Subgroup GQ) : (cG a G₁).relIndex (cG a G) = G₁.relIndex G :=
  Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj a).injective

theorem G_of_conj (c : π.IsConj a π') : π'.G = cG a π.G := SetLike.ext fun g => by
  have := (c.field (a⁻¹ * g * a)).trans (mem_cG a π.G _).symm
  simpa [mul_assoc] using this

theorem up_up {X : Type} (a : GQ) (f : GQ → X) : up a (up a⁻¹ f) = f := funext fun g => by simp [up, mul_assoc]

theorem isFn_up_inv (c : π.IsConj a π') {f : GQ → ℂ_[p]} (hf : IsFn π.G S f) : IsFn π'.G (a • S) (up a⁻¹ f) :=
  isFn_up (field_symm c.field) (by rwa [inv_smul_smul])

theorem isChar_up_inv {G' : Subgroup GQ} (h : ∀ g, a * g * a⁻¹ ∈ G' ↔ g ∈ G) {f : GQ → ℂ_[p]} (hf : IsChar G S f) :
    IsChar G' (a • S) (up a⁻¹ f) := isChar_up (field_symm h) (by rwa [inv_smul_smul])

theorem isBaseChange_conj (bc : π.IsBC π₁) (c : π.IsConj a π') (c₁ : π₁.IsConj a π₁') : π'.IsBC π₁' := by
  refine ⟨fun g hg => ?_, ?_⟩
  · have x := (field_symm c₁.field g).2 hg
    exact (field_symm c.field g).1 (bc.le x)
  · have h := PartialLFunctionIdentity.ae_smul (bc.frob.and (c.frob.and c₁.frob))
    filter_upwards [h] with w hw
    obtain ⟨⟨r, x, y⟩, e, e₁⟩ := hw a⁻¹
    rw [smul_inv_smul] at e e₁
    refine ⟨r, e.trans x, e₁.trans (y.trans ?_)⟩
    have d := PartialLFunctionIdentity.resDeg_smul c.field (a⁻¹ • w)
    have d₁ := PartialLFunctionIdentity.resDeg_smul c₁.field (a⁻¹ • w)
    rw [smul_inv_smul] at d d₁
    rw [d, d₁]

theorem katz_true (Z : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) (ha : a ∉ B.E) (TE : ∀ π : Form, π.N = 1 → ∃ π₀, π₀.G = π.G ∧ ArtinAllFieldsProofs.Z.G.IsTriv π₀)
    (AE : ∀ π : Form, π.N = 1 → ∃ χ, π.IsPadicAvatar B.ι χ) (le : π.G ≤ B.E) (c : π.IsConj a π') (hN : π'.N = 1)
    (m : B.IsModulus true π.G S (B.P true)) {f : GQ → ℂ_[p]} (hf : IsFn π.G S f) :
    B.katz true π S f = B.katz false π' (a • S) (up a⁻¹ f) := by
  have le' := le_E le c.field
  have m' : B.IsModulus false π'.G (a • S) (B.P false) := by
    have := isModulus_smul c.field ha m
    rwa [P_smul ha, Bool.not_true] at this
  obtain ⟨π₀, e, h⟩ := TE π' hN
  obtain ⟨ψ, av⟩ := AE π' hN
  have K := (katz_false Z le' h e av m').1
  have ha' : a⁻¹ ∉ B.E := fun h => ha (inv_mem_iff.1 h)
  have K' := isKatz_conj (s := false) (conj_symm c) ha' le' K
  rw [inv_smul_smul, P_smul ha', Bool.not_false] at K'
  have T := isKatz_conj (s := true) c ha le (katz_spec ⟨_, K'⟩)
  rw [P_smul ha, Bool.not_true] at T
  have u := unique_katz Z le' h e av m' T K (isFn_up_inv c hf)
  rw [← u]
  exact congrArg _ (up_up a f).symm

end ArtinAllFieldsLemmas.KatzMeasureFieldExtension

open ArtinSoluble ArtinSoluble.Z Pointwise ArtinAllFieldsLemmas.KatzMeasureFieldExtension in
theorem ArtinAllFieldsProofs.C.KatzMeasureRankOne.extension_holds : ArtinAllFieldsProofs.C.KatzMeasureRankOne.Extension := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.Extension
  intro p _ B _ Z L TE AE _ _ star G G₁ le le₁
  have TE' : ∀ π : Form, π.N = 1 → ∃ π₀, π₀.G = π.G ∧ ArtinAllFieldsProofs.Z.G.IsTriv π₀ := TE L
  have AE' : ∀ π : Form, π.N = 1 → ∃ χ, π.IsPadicAvatar B.ι χ := AE B.ι
  cases star with
  | false =>
    obtain ⟨u, u4, hu⟩ := Z.artin G G₁ le le₁
    exact ⟨u, u4, fun π π₁ S χ hN hN₁ eG eG₁ m hχ bc I _ α card hα inj =>
      artin_false Z le hu TE' AE' hN hN₁ eG eG₁ m hχ bc I α card hα inj⟩
  | true =>
    have ha : Qb.conj ∉ B.E := B.imaginary
    have fG := mem_cG Qb.conj G
    have fG₁ := mem_cG Qb.conj G₁
    obtain ⟨u, u4, hu⟩ := Z.artin (cG Qb.conj G) (cG Qb.conj G₁) (le_E le fG) (Subgroup.map_mono le₁)
    refine ⟨u, u4, fun π π₁ S χ hN hN₁ eG eG₁ m hχ bc I _ α card hα inj => ?_⟩
    subst eG eG₁
    obtain ⟨π', c⟩ := ArtinSoluble.X.D10.FactorInvariance.exists_conj π Qb.conj
    obtain ⟨π₁', c₁⟩ := ArtinSoluble.X.D10.FactorInvariance.exists_conj π₁ Qb.conj
    have n : π'.N = π.N := (ArtinSoluble.X.D10.FactorInvariance.conj c).2.2.1
    have n₁ : π₁'.N = 1 := (ArtinSoluble.X.D10.FactorInvariance.conj c₁).2.2.1.trans hN₁
    have m' : B.IsModulus false (cG Qb.conj π.G) (Qb.conj • S) (B.P false) := by
      have := isModulus_smul fG ha m
      rwa [P_smul ha, Bool.not_true] at this
    have hα' : ∀ i, IsChar (cG Qb.conj π.G) (Qb.conj • S) (up Qb.conj⁻¹ (α i)) ∧
        ∀ g ∈ cG Qb.conj π₁.G, up Qb.conj⁻¹ (α i) g = 1 := fun i =>
      ⟨isChar_up_inv fG (hα i).1, fun g hg => (hα i).2 _ ((field_symm fG₁ g).2 hg)⟩
    have fn {H : Subgroup GQ} {f : GQ → ℂ_[p]} (h : IsChar H S f) : IsFn H S f :=
      ⟨h.cont, fun g hg x hx y hy => by
        rw [h.mul g hg _ (mul_mem hx hy), h.mul g hg _ (mul_mem hy hx), h.mul x hx y hy, h.mul y hy x hx,
          mul_comm (f x)],
        fun v hv g hg i hi hI => by rw [h.mul g hg i hi, h.unr v hv i hi hI, mul_one]⟩
    have key := artin_false Z (le_E le fG) hu TE' AE' (n.trans hN) n₁ (G_of_conj c) (G_of_conj c₁) m'
      (isChar_up_inv fG hχ) (isBaseChange_conj bc c c₁) I (fun i => up Qb.conj⁻¹ (α i))
      (card.trans (relIndex_cG _ _ _).symm) hα' fun i j h => by
        obtain ⟨g, hg, d⟩ := inj i j h
        exact ⟨_, (fG g).2 hg, by simpa [ArtinAllFieldsLemmas.KatzMeasureFieldExtension.up, mul_assoc] using d⟩
    rw [katz_true Z ha TE' AE' (bc.le.trans le) c₁ n₁ (isModulus_res m bc.le) (fn (ArtinSoluble.Z.PadicHeckeCharacter.char_res hχ bc.le)),
      key, n]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    rw [katz_true Z ha TE' AE' le c (n.trans hN) m (fn (ArtinSoluble.Z.PadicHeckeCharacter.char_mul hχ (hα i).1))]
    rfl
