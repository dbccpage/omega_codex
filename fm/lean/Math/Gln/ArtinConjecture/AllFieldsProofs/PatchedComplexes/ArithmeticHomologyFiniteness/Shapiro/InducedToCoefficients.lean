import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Shapiro.LevelCosets
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory Limits Topology

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicShapiro
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch ArtinAllFields.Cx.Lc

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)
  {R : Type} [CommRing R] {S : Set (Pl K)} {J : Subgroup (GA K N)} (W : Rep.{0} R J) (H : Subgroup (GeneralLinearOver K N))

theorem coefAct_apply (h : H) (f : coef S (cong p K N) (typedJ S J W)) (a : GA K N) :
    (coefAct X S (typedJ S J W) H h f : GA K N → W) a = (f : GA K N → W) ((X.emb h)⁻¹ * a) := rfl

variable (p S J) in
def evL (g : GA K N) : coef S (cong p K N) (typedJ S J W) →ₗ[R] W where
  toFun f := (f : GA K N → W) g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (p S J) in
def V (g : GA K N) : Submodule R W := LinearMap.range (evL p S J W g)

theorem lvlHom_val (g : GA K N) (γ : lvl X S J H g) :
    (lvlHom X S J H g γ : GA K N) = part S (g⁻¹ * X.emb ((γ : H) : GeneralLinearOver K N) * g) := by
  change part S (conjEmb X H g (γ : H)) = _
  rw [conjEmb_apply]

theorem conj_inv_mem_levelGroup (g : GA K N) (γ : lvl X S J H g) :
    g⁻¹ * (X.emb ((γ : H) : GeneralLinearOver K N))⁻¹ * g ∈ LevelMulCongruenceOff p S J := by
  have := inv_mem ((mem_lvl X).1 γ.2)
  simpa [mul_assoc] using this

theorem ev_act (g : GA K N) (γ : lvl X S J H g) (f : coef S (cong p K N) (typedJ S J W)) :
    (coefAct X S (typedJ S J W) H (γ : H) f : GA K N → W) g = W.ρ (lvlHom X S J H g γ) ((f : GA K N → W) g) := by
  have hl := conj_inv_mem_levelGroup X H g γ
  rw [coefAct_apply]
  have e : (X.emb ((γ : H) : GeneralLinearOver K N))⁻¹ * g = g * (g⁻¹ * (X.emb ((γ : H) : GeneralLinearOver K N))⁻¹ * g) := by group
  rw [e, equiv_mem f.2 g _ hl]
  congr 2
  ext
  simp only [Subgroup.coe_inv, lvlHom_val, map_mul, map_inv]
  group

theorem V_stable (g : GA K N) (γ : lvl X S J H g) (w : W) (hw : w ∈ V p S J W g) :
    W.ρ (lvlHom X S J H g γ) w ∈ V p S J W g := by
  obtain ⟨f, rfl⟩ := hw
  exact ⟨coefAct X S (typedJ S J W) H (γ : H) f, ev_act X W H g γ f⟩

def ρV (g : GA K N) : Representation R (lvl X S J H g) (V p S J W g) where
  toFun γ := (W.ρ (lvlHom X S J H g γ)).restrict (fun w hw => V_stable X W H g γ w hw)
  map_one' := by ext w; simp
  map_mul' a b := by ext w; simp

abbrev LevelCoefficientRep₂ (g : GA K N) : Rep.{0} R (lvl X S J H g) := Rep.of (ρV X W H g)

example [IsNoetherianRing R] [Module.Finite R W] (g : GA K N) : Module.Finite R (V p S J W g) := inferInstance

variable (p S J) in
def fv (g : GA K N) (v : W) : GA K N → W := fun a =>
  if hx : g⁻¹ * a ∈ LevelMulCongruenceOff p S J then W.ρ ⟨part S (g⁻¹ * a), hx.1⟩⁻¹ v else 0

theorem cosetFunction_eq_cut (g : GA K N) (f : coef S (cong p K N) (typedJ S J W)) :
    fv p S J W g ((f : GA K N → W) g) = cut p S J g (f : GA K N → W) := by
  funext a
  by_cases hx : g⁻¹ * a ∈ LevelMulCongruenceOff p S J
  · simp only [fv, cut, dif_pos hx, if_pos hx]
    rw [← equiv_mem f.2 g _ hx, mul_inv_cancel_left]
  · simp [fv, cut, hx]

theorem cosetFunction_mem_coef (h : IsCompactOpenSubgroupAt S J) (g : GA K N) {v : W} (hv : v ∈ V p S J W g) :
    fv p S J W g v ∈ coef S (cong p K N) (typedJ S J W) := by
  obtain ⟨f, rfl⟩ := hv
  change fv p S J W g ((f : GA K N → W) g) ∈ _
  rw [cosetFunction_eq_cut]
  exact cut_mem h f.2 g

theorem cosetFunction_add (g : GA K N) (v w : W) : fv p S J W g (v + w) = fv p S J W g v + fv p S J W g w := by
  funext a; by_cases hx : g⁻¹ * a ∈ LevelMulCongruenceOff p S J <;> simp [fv, hx]

theorem cosetFunction_smul (g : GA K N) (r : R) (v : W) : fv p S J W g (r • v) = r • fv p S J W g v := by
  funext a; by_cases hx : g⁻¹ * a ∈ LevelMulCongruenceOff p S J <;> simp [fv, hx]

theorem cosetFunction_act (g : GA K N) (γ : lvl X S J H g) (v : W) (a : GA K N) :
    fv p S J W g (W.ρ (lvlHom X S J H g γ) v) a = fv p S J W g v ((X.emb ((γ : H) : GeneralLinearOver K N))⁻¹ * a) := by
  have hl := conj_inv_mem_levelGroup X H g γ
  have key : g⁻¹ * ((X.emb ((γ : H) : GeneralLinearOver K N))⁻¹ * a) = (g⁻¹ * (X.emb ((γ : H) : GeneralLinearOver K N))⁻¹ * g) * (g⁻¹ * a) := by group
  by_cases hx : g⁻¹ * a ∈ LevelMulCongruenceOff p S J
  · have hx' : g⁻¹ * ((X.emb ((γ : H) : GeneralLinearOver K N))⁻¹ * a) ∈ LevelMulCongruenceOff p S J := key ▸ mul_mem hl hx
    simp only [fv, dif_pos hx, dif_pos hx']
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, lvlHom_val, map_mul, map_inv]
    group
  · have hx' : g⁻¹ * ((X.emb ((γ : H) : GeneralLinearOver K N))⁻¹ * a) ∉ LevelMulCongruenceOff p S J := by
      intro k
      apply hx
      have := mul_mem (inv_mem hl) k
      rwa [key, ← mul_assoc, inv_mul_cancel, one_mul] at this
    simp only [fv, dif_neg hx, dif_neg hx']

variable (h : IsCompactOpenSubgroupAt S J)

def φg (g : GA K N) : LevelCoefficientRep₂ X W H g ⟶ Rep.res (lvl X S J H g).subtype (coefRep X S (typedJ S J W) H) :=
  Rep.ofHom
    ⟨{ toFun := fun v => ⟨fv p S J W g v.1, cosetFunction_mem_coef W h g v.2⟩
       map_add' := fun v w => Subtype.ext (cosetFunction_add W g v.1 w.1)
       map_smul' := fun r v => Subtype.ext (cosetFunction_smul W g r v.1) },
     fun γ => by
       ext v a
       exact cosetFunction_act X W H g γ v.1 a⟩

def Ψg (g : GA K N) : Rep.ind (lvl X S J H g).subtype (LevelCoefficientRep₂ X W H g) ⟶ coefRep X S (typedJ S J W) H :=
  (Rep.indResHomEquiv (lvl X S J H g).subtype (LevelCoefficientRep₂ X W H g) (coefRep X S (typedJ S J W) H)).symm (φg X W H h g)

theorem Ψg_mk (g : GA K N) (x : H) (v : V p S J W g) :
    (Ψg X W H h g).hom (Representation.IndV.mk (lvl X S J H g).subtype (ρV X W H g) x v) =
      coefAct X S (typedJ S J W) H x⁻¹ ⟨fv p S J W g v.1, cosetFunction_mem_coef W h g v.2⟩ := by
  simp [Ψg, Rep.indResHomEquiv_symm_apply]
  rfl

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicShapiro
