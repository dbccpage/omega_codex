import Gln.ArtinConjecture.GaloisFields.LocalFields.KrasnerGlobalization.Conjugation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.KrasnerLocalFields
open LocalCorrespondence LocalCorrespondence.LF

section
variable {x y : LF} (hL : LocalCorrespondence.LLC) (e : Ext x y)
include hL

theorem im_uniq (w' : y.W) : ∃! w, e.Im w' w := hL.2.1.2.1 x y e w'

def iota (w' : y.W) : x.W := (im_uniq hL e w').exists.choose

theorem iota_im (w' : y.W) : e.Im w' (iota hL e w') := (im_uniq hL e w').exists.choose_spec

theorem iota_eq {w' : y.W} {w : x.W} (h : e.Im w' w) : iota hL e w' = w :=
  (im_uniq hL e w').unique (iota_im hL e w') h

omit hL in
theorem im_one : e.Im 1 1 := fun _ => rfl

omit hL in
theorem im_mul {a' b' : y.W} {a b : x.W} (ha : e.Im a' a) (hb : e.Im b' b) : e.Im (a' * b') (a * b) := by
  intro z
  show e.b (a.1.1 (b.1.1 z)) = a'.1.1 (b'.1.1 (e.b z))
  rw [ha, hb]

def iotaHom : y.W →* x.W where
  toFun := iota hL e
  map_one' := iota_eq hL e (im_one e)
  map_mul' a b := iota_eq hL e (im_mul e (iota_im hL e a) (iota_im hL e b))

theorem iota_fst (w' : y.W) : (iota hL e w').1.1 = conj e w'.1.1 := by
  ext z
  rw [conj_apply]
  apply e.b.injective
  rw [RingEquiv.apply_symm_apply]
  exact iota_im hL e w' z

theorem iota_snd : ∃ f : ℕ, ∀ w' : y.W, (iota hL e w').1.2 = w'.1.2 ^ f := by
  obtain ⟨f, -, hf⟩ := im_ex e
  refine ⟨f, fun w' => ?_⟩
  obtain ⟨w, hi, hd⟩ := hf w'
  rw [iota_eq hL e hi]
  have h : Multiplicative.toAdd w.1.2 = Multiplicative.toAdd (w'.1.2 ^ f) := by
    rw [toAdd_pow, nsmul_eq_mul]; exact hd
  exact Multiplicative.toAdd.injective h

theorem iota_cont : Continuous (iotaHom hL e) := by
  obtain ⟨f, hf⟩ := iota_snd hL e
  have h1 : Continuous fun w' : y.W => ((iotaHom hL e w' : x.W) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) := by
    have : (fun w' : y.W => ((iotaHom hL e w' : x.W) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ)) =
        fun w' => (conj e w'.1.1, w'.1.2 ^ f) := by
      funext w'; exact Prod.ext (iota_fst hL e w') (hf w')
    rw [this]
    exact ((conj_cont e).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_of_discreteTopology (f := fun a : Multiplicative ℤ => a ^ f)).comp
        (continuous_snd.comp continuous_subtype_val))
  exact continuous_induced_rng.2 h1

theorem im_open (S : Set x.W) (hS : IsOpen S) : IsOpen {w' : y.W | ∃ w ∈ S, e.Im w' w} := by
  have : {w' : y.W | ∃ w ∈ S, e.Im w' w} = iotaHom hL e ⁻¹' S := by
    ext w'
    constructor
    · rintro ⟨w, hw, hi⟩
      show iota hL e w' ∈ S
      rw [iota_eq hL e hi]; exact hw
    · intro h
      exact ⟨_, h, iota_im hL e w'⟩
  rw [this]
  exact hS.preimage (iota_cont hL e)

end
end ArtinGaloisProofs.KrasnerLocalFields
