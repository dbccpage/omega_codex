import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def TwistedKaehlerDifferential (_σ : ConstantPreservingAut₃ k F) : Type u := KaehlerDifferential k F

instance twistedKaehler_addCommGroup (σ : ConstantPreservingAut₃ k F) : AddCommGroup (TwistedKaehlerDifferential σ) :=
  inferInstanceAs (AddCommGroup (KaehlerDifferential k F))

instance twistedKaehlerDifferential_module (σ : ConstantPreservingAut₃ k F) : Module F (TwistedKaehlerDifferential σ) :=
  Module.compHom (KaehlerDifferential k F) σ.σ.toRingHom

instance twistedKaehler_module_constants (σ : ConstantPreservingAut₃ k F) : Module k (TwistedKaehlerDifferential σ) :=
  Module.compHom (KaehlerDifferential k F) (σ.σ.toRingHom.comp (algebraMap k F))

instance twistedKaehlerDifferential_isScalarTower (σ : ConstantPreservingAut₃ k F) : IsScalarTower k F (TwistedKaehlerDifferential σ) :=
  ⟨fun c f ω => by
    show σ.σ (c • f) • (show KaehlerDifferential k F from ω) =
      σ.σ (algebraMap k F c) • σ.σ f • (show KaehlerDifferential k F from ω)
    rw [Algebra.smul_def, map_mul, mul_smul]⟩

def TwistedKaehlerDerivation (σ : ConstantPreservingAut₃ k F) : Derivation k F (TwistedKaehlerDifferential σ) :=
  Derivation.mk'
    { toFun := fun f => (dd (k := k) (σ.σ f) : KaehlerDifferential k F)
      map_add' := fun a b => by
        show dd (k := k) (σ.σ (a + b)) = dd (k := k) (σ.σ a) + dd (k := k) (σ.σ b)
        simp only [dd, map_add]
      map_smul' := fun c f => by
        show dd (k := k) (σ.σ (c • f)) = σ.σ (algebraMap k F c) • dd (k := k) (σ.σ f)
        obtain ⟨c', hc'⟩ := σ.keep c
        rw [Algebra.smul_def, map_mul, hc', ← Algebra.smul_def]
        simp only [dd, Derivation.map_smul, algebraMap_smul] }
    (fun a b => by
      show dd (k := k) (σ.σ (a * b)) = σ.σ a • dd (k := k) (σ.σ b) + σ.σ b • dd (k := k) (σ.σ a)
      simp only [dd, map_mul, Derivation.leibniz])

theorem exists_autActionOnForms (q : ℕ) : AutActsOnForms.{u} q := by
  intro k F _ _ _ _ _ _ _ _ g _ _ _ _ σ
  let L := (TwistedKaehlerDerivation σ).liftKaehlerDifferential
  refine ⟨AddMonoidHom.mk' (fun ω => (show KaehlerDifferential k F from L ω)) L.map_add,
    ⟨fun f ω => L.map_smul f ω, fun f => ?_⟩⟩
  exact Derivation.liftKaehlerDifferential_comp_D (TwistedKaehlerDerivation σ) f

end

end O
end PadicSections
