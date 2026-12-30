import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardTypes
import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.PlacesAbovePrime
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
noncomputable section
namespace ArtinSoluble.Main.Periods
open R.Construct NumberField
open FrobeniusInertiaGalois₂ (Gal mem_Gal Gal_anti isOpen_Gal)
open ArtinGalois.Data (LieOverSamePlace)

theorem exists_base (B : ArtinGalois.Fam.Base) : ∃ Bz : Z.Base B.p, Bz.Fits ∧ Bz.IsStd := by
  have index := (index_Gal B.E).trans B.dE
  have split : ∀ v : QPlace, v.char = B.p → v.D ≤ Gal B.E := fun v hv d hd => by_contra fun h => by
    have key : ∀ w : RamanujanSelberg.Pl B.E, (B.p : 𝓞 B.E) ∈ w.asIdeal → w.asIdeal = v.ideal.under _ := fun w hw => by
      obtain ⟨u, hu, e⟩ := Z.Std.exists_above _ w.isPrime hw
      obtain ⟨g, rfl⟩ := QPlace.exists_smul_eq (hv.trans hu.symm)
      exact e.symm.trans (samePl_iff.2 ((em (g ∈ Gal B.E)).elim (⟨g, ·, rfl⟩) fun k =>
        ⟨g * d, (Subgroup.mul_mem_iff_of_index_two index).2 (iff_of_false k h), by rw [mul_smul, QPlace.mem_D.1 hd]⟩))
    obtain ⟨w, w', ne, a, b⟩ := B.spl
    exact ne (IsDedekindDomain.HeightOneSpectrum.ext ((key w a).trans (key w' b).symm))
  let A : Z.Base B.p := {
    odd := by have := B.h7; omega
    ι := (algebraMap (PadicAlgCl B.p) _).comp B.iC.symm.toRingHom, E := ⟨Gal B.E, isOpen_Gal B.E⟩, index, split, Ω := 1, Ω_ne := one_ne_zero
    imaginary := fun h => IsTotallyComplex.complexEmbedding_not_isReal (Z.K.embOf B.E 1)
      (Z.Std.conjugate_embOf.trans (Z.Std.embOf_eq.2 (by rw [mul_one, mul_one]; exact (Gal B.E).inv_mem h))) }
  have e : ∀ a, A.ι (B.iC a) = a := fun a => congrArg (algebraMap (PadicAlgCl B.p) ℂ_[B.p]) (B.iC.symm_apply_apply a)
  exact ⟨{ A with Ω := _, Ω_ne := (Z.Std.isType_base A).periodOf_ne A.odd B.iC e 1 }, ⟨e, rfl⟩,
    B.iC.symm.surjective.range_comp (algebraMap (PadicAlgCl B.p) ℂ_[B.p]), rfl⟩

variable {B : ArtinGalois.Fam.Base} (Δ : Data B) {Bz : Z.Base B.p}

theorem emb_one (h : Bz.Fits) : Bz.emb 1 = Δ.d3.j := RingHom.ext fun x => UniformSpace.Completion.coe_injective _
  ((Bz.coe_emb 1 x).trans (by rw [Δ.toC, h.ι, Δ.base.2.2.2.1]; rfl))

theorem inducedPlace_one (h : Bz.Fits) : (Bz.inducedPlace 1).ideal = Δ.d3.P :=
  Ideal.ext fun x => (Bz.ind_inducedPlace 1 x).trans (by rw [emb_one Δ h]; exact (Δ.d3.hP x).symm)

theorem exists_emb (h : Bz.Fits) {P : Ideal AlgebraicIntegers₃} (hp : P.IsMaximal) (hP : LieOverSamePlace Δ.d2.E P Δ.d3.P) : ∃ g ∈ Bz.E, (Bz.inducedPlace g).ideal = P := by
  rw [← inducedPlace_one Δ h, ← Δ.base.2.2.2.2] at hP
  obtain ⟨g, hg, e⟩ := (samePl_iff (w := ⟨P, hp⟩)).1 hP
  exact ⟨g⁻¹, h.E.ge (inv_mem hg), by rw [← one_mul g⁻¹, Bz.inducedPlace_mul, inv_inv, e]⟩

theorem cm (g : GQ) : Qb.conj⁻¹ * (g * Qb.conj * g⁻¹) ∈ Gal Δ.d7.kk := by
  have k : ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → c ∈ Gal Δ.d7.frakKPlus := fun c h =>
    mem_sup.2 ⟨mem_Gal.2 (Δ.d7.st2.1.2.2.2.1 c h), mem_Gal.2 (Δ.d7.st3.1.2.2.2.1 c h)⟩
  have := mul_mem (inv_mem (k Qb.conj ⟨Qb.toC, Qb.toComplex_conj⟩))
    (k (g * Qb.conj * g⁻¹) ⟨Qb.toC.comp g.symm, fun x => by simp [Qb.toComplex_conj]⟩)
  exact mem_sup.2 ⟨(mem_k (Gal_anti (field_le_largerField _) this)).2 (by simp only [map_mul, map_inv, mul_inv_cancel_comm, inv_mul_cancel]), this⟩

theorem exists_flip_at (c7 : Δ.d7.Claims) (h : Bz.Fits) {τ} (hP : LieOverSamePlace Δ.d2.E (Bz.inducedPlace τ).ideal Δ.d3.P)
    (hv : ¬ LieOverSamePlace Δ.d7.kk (Bz.inducedPlace τ).ideal Δ.d7.fv) : ∃ F : Z.Flip Bz, Δ.IsFlip F ∧ F.τ₀ = τ ∧ F.IsStd := by
  have hτ : τ ∈ Bz.E := by
    obtain ⟨g, hg, e⟩ := exists_emb Δ h inferInstance hP
    obtain ⟨s, rfl⟩ := (Bz.inducedPlace_eq_iff ..).1 (QPlace.ext e.symm)
    exact mul_mem hg (Bz.split _ (Bz.char_inducedPlace g) ((Bz.mem_D_inducedPlace g).2 ⟨s, rfl⟩))
  obtain ⟨t, ht, e⟩ := (samePl_iff (w := ⟨_, Δ.d7.hfv.1.1⟩) (v := ⟨_, Δ.d3.o0.1⟩)).1 Δ.d7.hfv.2
  have := (samePl_iff (A := Δ.d2.E)).2 ⟨t, (mem_sup.1 (mem_sup.1 ht).1).1, e⟩
  obtain ⟨σ, hσ, eσ⟩ := exists_emb Δ h Δ.d7.hfv.1.1 (this.trans Δ.d3.e0)
  obtain ⟨Ω, _, std⟩ := Z.Std.exists_flip B.iC h.ι {
    seven_le := B.h7, k := ⟨Gal Δ.d7.kk, isOpen_Gal _⟩, cm := cm Δ, τ₀ := τ, τ₀_mem := hτ, v := Bz.inducedPlace τ, Ω := 1, Ω_ne := fun _ _ => one_ne_zero
    le_E := fun g hg => h.E.ge (by rw [Δ.base.2.2.2.2]; exact (mem_sup.1 (mem_sup.1 (mem_sup.1 hg).1).1).1)
    unr := fun v hv g hg => mem_Gal.2 (c7.1 _ v.isMaximal (isOver hv).2 g hg 1)
    v_mem := by simp [Bz.placesOf_eq]
    deg := fun le => by
      have : Fact (1 < 2 * Δ.d7.n0) := ⟨by have := Δ.d7.n0p.pos; omega⟩
      obtain ⟨d, sj, ov⟩ := P.exists_overHom B.p (2 * Δ.d7.n0)
      obtain ⟨s, hs⟩ := sj (.ofAdd 1)
      simpa [ov, hs] using (BoundaryDataConstruction.loc_mem c7 hP s).1 (le ((Bz.mem_D_inducedPlace τ).2 ⟨s, rfl⟩))
    second := ⟨Bz.inducedPlace σ, (Bz.placesOf_eq _).ge ⟨σ, iff_of_true hσ rfl, rfl⟩, fun g hg e => hv (by
      rw [← eσ]; exact ((samePl_iff (A := Δ.d7.kk)).2 ⟨g, hg, e⟩).symm)⟩ }
  refine ⟨_, ?_, ?_, std⟩
  exacts [⟨fun _ => .rfl, hv⟩, rfl]

theorem exists_flip (c7 : Δ.d7.Claims) (h : Bz.Fits) {P : Ideal AlgebraicIntegers₃} (hp : ArtinGalois.Data.Over B.p P) (hP : LieOverSamePlace B.E P Δ.d3.P)
    (hv : ¬ LieOverSamePlace Δ.d7.kk P Δ.d7.fv) : ∃ F : Z.Flip Bz, Δ.IsFlip F ∧ LieOverSamePlace Δ.d7.kk F.v.ideal P ∧ F.IsStd := by
  rw [Δ.base.2.2.2.2] at hP
  obtain ⟨τ, -, rfl⟩ := exists_emb Δ h hp.1 hP
  obtain ⟨F, a, rfl, b⟩ := exists_flip_at Δ c7 h hP hv
  exact ⟨F, a, by rw [show F.v = Bz.inducedPlace F.τ₀ by simpa [Bz.placesOf_eq] using F.v_mem]; rfl, b⟩

end ArtinSoluble.Main.Periods
