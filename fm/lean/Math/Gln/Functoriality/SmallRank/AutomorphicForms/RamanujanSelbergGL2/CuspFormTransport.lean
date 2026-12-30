import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.UnipotentMeasure
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
namespace Cus
variable {K : Type} [Field K] [NumberField K]
abbrev wt : Fin 2 → ℤ := fun a => if a ≤ 0 then 1 else 0
theorem ad_ext {a b : Ad K} (h1 : ∀ w : RP K, evI w.1 a = evI w.1 b) (h2 : ∀ w : CP K, evI w.1 a = evI w.1 b)
    (h3 : a.2 = b.2) : a = b :=
  Prod.ext (funext fun w => (w.isReal_or_isComplex).elim (fun h => h1 ⟨w, h⟩) fun h => h2 ⟨w, h⟩) h3
theorem one_ent {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a b : Fin 2) :
    f ((1 : Matrix (Fin 2) (Fin 2) A) a b) = (1 : Matrix (Fin 2) (Fin 2) B) a b := by
  simp [one_apply, apply_ite f]
theorem rad_n {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A) :
    SymplecticTransfer.Rad wt (GeneralLinearGroup.map f (n x)).val := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [n, wt] at h ⊢
variable {e : G K ≃ₜ* AdelicGLTwo₄ K} (hE : IsE e)
include hE
theorem ent {g : G K} (h : e g ∈ adelicUnipotentRadical K (Fin 2) wt) (a b : Fin 2) (l : wt a ≤ wt b) :
    g.val a b = (1 : Matrix (Fin 2) (Fin 2) (Ad K)) a b := by
  obtain ⟨h1, h2, h3⟩ := mem_adelicUnipotentRadical.1 h
  refine ad_ext (fun w => (ringEquivRealOfIsReal w.2).injective ?_) (fun w => (ringEquivComplexOfIsComplex w.2).injective ?_) ?_
  · have := h1 w a b l
    rw [((hE g).1 w)] at this
    exact this.trans (one_ent ((ringEquivRealOfIsReal w.2).toRingHom.comp (evI w.1)) a b).symm
  · have := h2 w a b l
    rw [((hE g).2.1 w)] at this
    exact this.trans (one_ent ((ringEquivComplexOfIsComplex w.2).toRingHom.comp (evI w.1)) a b).symm
  · have := h3 a b l
    rw [((hE g).2.2)] at this
    exact this.trans (one_ent (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)) a b).symm
theorem eq_n {g : G K} (h : e g ∈ adelicUnipotentRadical K (Fin 2) wt) : g = n (g.val 0 1) := Units.ext (by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [n] using ent hE h 0 0 le_rfl
  · simp [n]
  · simpa [n] using ent hE h 1 0 (by simp [wt])
  · simpa [n] using ent hE h 1 1 le_rfl)
theorem n_rad (x : Ad K) : e (n x) ∈ adelicUnipotentRadical K (Fin 2) wt := mem_adelicUnipotentRadical.2
  ⟨fun w => by rw [(hE _).1 w]; exact rad_n _ x, fun w => by rw [(hE _).2.1 w]; exact rad_n _ x,
    by rw [(hE _).2.2]; exact rad_n _ x⟩
theorem unipotent_mem_normOne (x : Ad K) : e (n x) ∈ G1 K (Fin 2) := mem_normOneSubgroup.2 (by rw [adelicDet_eq_one_of_mem_unipotentRadical (n_rad hE x), ideleNorm_one₂])
omit hE
theorem n_cont : Continuous (n : Ad K → G K) := by
  refine SymplecticTransfer.cont_gl ?_ ?_ <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [n] <;> fun_prop
theorem n_add (x y : Ad K) : (n (x + y) : G K) = n x * n y := Units.ext (by simp [n, add_comm])
include hE
def Phi : Ad K ≃ₜ (adelicUnipotentRadical K (Fin 2) wt).subgroupOf (G1 K (Fin 2)) where
  toFun x := ⟨⟨e (n x), unipotent_mem_normOne hE x⟩, Subgroup.mem_subgroupOf.2 (n_rad hE x)⟩
  invFun u := (e.symm u.1.1).val 0 1
  left_inv x := by simp [n]
  right_inv u := Subtype.ext (Subtype.ext (by
    have h : e (e.symm u.1.1) ∈ adelicUnipotentRadical K (Fin 2) wt := by
      rw [e.apply_symm_apply]; exact Subgroup.mem_subgroupOf.1 u.2
    show e (n _) = _
    rw [← eq_n hE h, e.apply_symm_apply]))
  continuous_toFun := (e.continuous.comp n_cont).subtype_mk _ |>.subtype_mk _
  continuous_invFun := by
    exact (SymplecticTransfer.gl_entry_cont 0 1).comp (e.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
theorem Phi_add (x y : Ad K) : Phi hE (x + y) = Phi hE x * Phi hE y :=
  Subtype.ext (Subtype.ext (by
    show e (n (x + y)) = e (n x) * e (n y)
    rw [n_add, map_mul]))
omit hE
theorem map_n {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A) :
    GeneralLinearGroup.map f (n x) = n (f x) :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [n])
include hE
theorem Phi_mem (h1 : ∀ γ, e (GeneralLinearGroup.map (algebraMap K (Ad K)) γ) = rationalToAdelicGL₄ K _ γ) (a : Ad K) :
    a ∈ AdeleRing.principalSubgroup (𝓞 K) K ↔ Phi hE a ∈ (Γ1 K (Fin 2)).subgroupOf _ := by
  rw [Subgroup.mem_subgroupOf, mem_Γ1]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨n b, by rw [← h1, map_n]; rfl⟩
  · rintro ⟨γ, hγ⟩
    have : GeneralLinearGroup.map (algebraMap K (Ad K)) γ = n a := e.injective ((h1 γ).trans hγ)
    refine ⟨γ.val 0 1, ?_⟩
    have := congrArg (fun g : G K => g.val 0 1) this
    simpa [n] using this
end Cus
open Cus in
theorem isoC : IsoC := fun hB K _ _ e φ hE hφ => by
  obtain ⟨h1, -, -, -, h5⟩ := hB K e hE
  refine ⟨hφ.cont.comp e.symm.continuous, fun γ g => ?_, fun z => ?_, ?_, ?_, ?_⟩
  · show φ (e.symm (rationalToAdelicGL₄ K _ γ * g)) = φ (e.symm g)
    rw [← h1, map_mul, e.symm_apply_apply]
    exact hφ.inv γ _
  · obtain ⟨z', hz⟩ := h5 z
    obtain ⟨c, hc⟩ := hφ.cen z'
    exact ⟨c, fun g => by
      show φ (e.symm (scA z * g)) = c * φ (e.symm g)
      rw [← hz, map_mul, e.symm_apply_apply, hc]⟩
  · obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun g => hC _⟩
  · rintro U ⟨c, ⟨b, hb⟩, rfl⟩ ν E ⟨hν, hF, -, -⟩ g
    obtain rfl : c = 0 := by omega
    have : BorelSpace (Ad K) := ⟨rfl⟩
    obtain ⟨μ, a1, a2, a3⟩ := transfer (Phi hE) (Phi_add hE) (AdeleRing.principalSubgroup (𝓞 K) K)
      ((Γ1 K (Fin 2)).subgroupOf _) (Phi_mem hE h1) ν E hν hF
    refine (a3.setIntegral_preimage_emb (Phi hE).measurableEmbedding _ E).symm.trans ?_
    refine Eq.trans ?_ (hφ.cusp μ _ a2 (e.symm g.1))
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show φ (e.symm (e (n x) * g.1)) = _
    rw [map_mul, e.symm_apply_apply]
  · intro h
    refine hφ.ne (funext fun g => ?_)
    simpa using congrFun h (e g)
end GT
