import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GoodPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.MaximalProPKernel
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.r14_eq
open ArtinGalois.ReciprocityTheoremAssembly
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {τ : 𝔾 p}

theorem poly_conj {G n A : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing A] (ρ : Det G n A) (h g : G) :
    ρ.poly (h * g * h⁻¹) = ρ.poly g := by
  obtain ⟨A₀, B, _, _, i, f, r, P, hi, h1, h2⟩ := ρ.exists_rep
  rw [← h2, ← h2]
  congr 1
  refine Polynomial.map_injective i hi ?_
  rw [h1, h1, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly]
  congr 1
  have := Matrix.charpoly_units_conj (r.toHomUnits h) (r g)
  have e : r h⁻¹ = ((r.toHomUnits h)⁻¹ : (Matrix n n B)ˣ) := by rw [← map_inv]; rfl
  rw [map_mul, map_mul, e]
  exact (congrArg (fun M => (r h * r g * M).charpoly) (Matrix.coe_units_inv (r.toHomUnits h))).trans this

theorem isCont_equiv {A T : Type} [CommRing A] [TopologicalSpace T] (e : A ≃+* A) {f : T → A} (hf : IsCont A f) :
    IsCont A fun t => e (f t) := by
  obtain ⟨N, hN, hm, hc⟩ := hf
  refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun n t => ?_⟩
  filter_upwards [hc n t] with t' ht'
  have h1 : f t' - f t ∈ Ring.jacobson A ^ n := by
    have := Submodule.smul_mono le_rfl (le_top : N ≤ ⊤) ht'
    simpa [Ideal.mul_top] using this
  have hJ : Ideal.map (e : A →+* A) (Ring.jacobson A) ≤ Ring.jacobson A :=
    haveI : RingHomSurjective (e : A →+* A) := ⟨e.surjective⟩
    Ideal.map_le_iff_le_comap.2 (Ring.le_comap_jacobson _)
  have h2 := Ideal.pow_right_mono hJ n (Ideal.map_pow (e : A →+* A) _ n ▸ Ideal.mem_map_of_mem _ h1)
  simpa [Ideal.mul_top] using h2

structure Nrm (D : Setting p) (τ : 𝔾 p) : Prop where
  K : ∀ x, τ * x * τ⁻¹ ∈ D.K ↔ x ∈ D.K
  c : τ * D.c * τ⁻¹ * D.c⁻¹ ∈ D.K
  R : ∀ w, τ • w ∈ D.R ↔ w ∈ D.R

def cj (hn : Nrm D τ) : D.GK →* D.GK where
  toFun g := ⟨τ * g * τ⁻¹, (hn.K _).2 g.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp [mul_assoc])

theorem continuous_conj_of_normalizes (hn : Nrm D τ) : Continuous (cj hn) :=
  Continuous.subtype_mk ((IsTopologicalGroup.continuous_conj τ).comp continuous_subtype_val) _

theorem levelKer_conj (hn : Nrm D τ) {x : 𝔾 p} (hx : x ∈ D.levelKer D.pR) : τ * x * τ⁻¹ ∈ D.levelKer D.pR := by
  refine (Subgroup.topologicalClosure_minimal _ ?_ ?_ hx : x ∈ (D.levelKer D.pR).comap (MulAut.conj τ).toMonoidHom)
  · refine sup_le (fun y hy => ?_) ?_
    · refine Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (conj_mem_proPKer (fun z => ?_) hy))
      show τ * z * τ⁻¹ ∈ D.Kω ↔ z ∈ D.Kω
      rw [D.mem_Kω, D.mem_Kω, hn.K z, map_mul, map_mul, map_inv, mul_comm (D.ω τ), mul_inv_cancel_right]
    · refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
        ((Subgroup.isClosed_topologicalClosure _).preimage (IsTopologicalGroup.continuous_conj τ))
      rintro _ ⟨w, hw, g, hg, y, hy, rfl⟩
      refine Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right
        (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨τ • w, ?_, τ * g * τ⁻¹, (hn.K _).2 hg,
          τ * y * τ⁻¹, ⟨Place.conj_mem_I_smul.2 hy.1, (hn.K _).2 hy.2⟩, by simp [mul_assoc]⟩)))
      simpa [Setting.pR, hn.R] using hw
  · exact (Subgroup.isClosed_topologicalClosure _).preimage (IsTopologicalGroup.continuous_conj τ)

theorem good_smul (hn : Nrm D τ) {w : Place p} (hw : D.Good w) : D.Good (τ • w) := by
  obtain ⟨h, x, hx, hK, hne⟩ := hw
  refine ⟨by simpa using h, τ * x * τ⁻¹, Place.conj_mem_D_smul.2 hx, (hn.K _).2 hK, fun e => hne ?_⟩
  refine toTor_eq_one.2 fun a ha => ?_
  have hn' : ∀ z : D.GK, τ⁻¹ * (z : 𝔾 p) * τ ∈ D.K := fun z => (hn.K _).1 (by simp [mul_assoc])
  let f : D.GK →* D.GK :=
    { toFun := fun z => ⟨τ⁻¹ * z * τ, hn' z⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun y z => Subtype.ext (by simp [mul_assoc]) }
  have hf : Continuous f :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have key := toTor_eq_one.1 e (fun z => a (f z)) ⟨ha.continuous.comp hf, fun _ _ => by rw [map_mul, ha.map_mul],
    fun v hv y hy => ha.unram (τ⁻¹ • v) (by simpa using hv) _ (by
      show τ⁻¹ * (y : 𝔾 p) * τ ∈ _
      simpa using (Place.conj_mem_I_smul (g := τ⁻¹) (w := v) (x := (y : 𝔾 p))).2 hy), fun y z hyz => ?_⟩
  · have e1 : f ⟨τ * x * τ⁻¹, (hn.K _).2 hK⟩ = ⟨x, hK⟩ := Subtype.ext (by simp [f, mul_assoc])
    rwa [e1] at key
  · let k : D.GK := f ⟨_, hn.c⟩⁻¹
    have hc : D.c * (f y : 𝔾 p) * D.c⁻¹ ∈ D.K := D.conj_mem_K D.c_mem_F (f y).2
    have hh : f z * k = k * ⟨_, hc⟩ := by
      ext; simp [k, f, hyz, mul_assoc]
    have h := congrArg a hh
    rw [ha.map_mul, ha.map_mul, ha.conj (f y) ⟨_, hc⟩ rfl] at h
    linear_combination h

theorem isRho_twist {k : PadicCoefficientRing₂ p} {m : ℕ} {X : Fam D k m} {ρ : Det D.GK (ZMod p) X.T} (hρ : IsRho X ρ) (hn : Nrm D τ)
    (γ : X.T ≃+* X.T) (hH : ∀ w ∉ D.pR, (X.H w).map γ.toRingHom = X.H (τ • w)) :
    IsRho X ((ρ.map γ.symm.toRingHom).comp (cj hn)) where
  cont n := by
    have := isCont_equiv γ.symm ((hρ.cont n).comp (continuous_conj_of_normalizes hn))
    simpa using this
  lev g h hh := by
    simp only [Det.comp_poly, Det.map_poly, map_mul]
    rw [hρ.lev _ _ (levelKer_conj hn hh)]
  pol g g' e := by
    simp only [Det.comp_poly, Det.map_poly, map_inv]
    congr 1
    have hc : D.c * (cj hn g : 𝔾 p) * D.c⁻¹ ∈ D.K := D.conj_mem_K D.c_mem_F (cj hn g).2
    rw [← hρ.pol (cj hn g) ⟨_, hc⟩ rfl, ← poly_conj ρ ⟨_, hn.c⟩ ⟨_, hc⟩]
    congr 1
    ext; simp [cj, e, mul_assoc]
  deep w hw hd hR g hg := by
    have hp : w ∉ D.pR := fun h => h.elim hw.1 hR
    simp only [Det.comp_poly, Det.map_poly]
    rw [hρ.deep (τ • w) (good_smul hn hw) (hd.conj hn.K) (fun h => hR ((hn.R w).1 h)) (cj hn g) (hg.conj hn.K),
      ← hH w hp, Polynomial.map_map]
    simp

theorem nrm {D D' : Setting p} {f : ℕ} (hE : Ext D D') (C : Cyc D.F f) (hC : C.Cuts D'.F) {τ : 𝔾 p} (hτ : τ ∈ D.K) :
    Nrm D' τ := by
  have hτF : τ ∈ D.F := D.K_le_F hτ
  have hc : D'.c ∈ D.F := hC.1 D'.c_mem_F
  have hK : ∀ x, x ∈ D'.K ↔ x ∈ D.K ∧ x ∈ D'.F := fun x => by rw [hE.K]; rfl
  have hconj : ∀ g : 𝔾 p, g ∈ D.F → ∀ x, g * x * g⁻¹ ∈ D.K ↔ x ∈ D.K := fun g hg x =>
    ⟨fun h => by simpa [mul_assoc] using D.conj_mem_K (inv_mem hg) h, D.conj_mem_K hg⟩
  have key : ∀ g : 𝔾 p, g ∈ D.F → ∀ x, x ∈ D'.F → g * x * g⁻¹ ∈ D'.F := fun g hg x hx => by
    have h1 := (hC.2 ⟨x, hC.1 hx⟩).1 hx
    refine (hC.2 (⟨g, hg⟩ * ⟨x, hC.1 hx⟩ * ⟨g, hg⟩⁻¹)).2 ?_
    rw [map_mul, map_mul, map_inv, h1, mul_one, mul_inv_cancel]
  refine ⟨fun x => ?_, ?_, fun w => ?_⟩
  · rw [hK, hK, hconj τ hτF]
    refine and_congr_right fun _ => ⟨fun h => ?_, key τ hτF x⟩
    simpa [mul_assoc] using key τ⁻¹ (inv_mem hτF) _ h
  · rw [hK]
    refine ⟨?_, mul_mem (key τ hτF _ D'.c_mem_F) (inv_mem D'.c_mem_F)⟩
    have : τ * D'.c * τ⁻¹ * D'.c⁻¹ = τ * (D'.c * τ⁻¹ * D'.c⁻¹) := by simp [mul_assoc]
    rw [this]
    exact mul_mem hτ (D.conj_mem_K hc (inv_mem hτ))
  · rw [hE.R]
    exact ⟨fun h => by simpa using D.R_primeSet.stable _ (inv_mem hτF) _ h, D.R_primeSet.stable _ hτF w⟩

end ArtinGaloisProofs.r14_eq

open ArtinGaloisProofs.r14_eq in
theorem ArtinGalois.ReciprocityTheoremAssembly.r14_Eq_holds : ArtinGalois.ReciprocityTheoremAssembly.R14_Eq := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.R14_Eq
  intro _ p _ 𝓦 hL 𝔰 g g' e
  have hn : Nrm (𝓦.D 𝔰.i') 𝔰.τ := nrm (hL.ext 𝔰.h) 𝔰.C 𝔰.cuts 𝔰.τ.2
  have h := (hL.r01 𝔰.i' 𝔰.k).uniq _ (isRho_twist (hL.r01 𝔰.i' 𝔰.k).rho hn 𝔰.γ 𝔰.gam.H)
  have hg : cj hn g = g' := Subtype.ext e.symm
  conv_lhs => rw [← h]
  simp [hg, Polynomial.map_map]
