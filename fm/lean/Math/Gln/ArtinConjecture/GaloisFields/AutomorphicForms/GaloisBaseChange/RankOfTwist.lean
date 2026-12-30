import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisBaseChange.NiceSums
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.BaseChangeGaloisConductor
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)

theorem exists_snd_eq_add_of_mem_tenR {P Q : RealParameter₄} {c : SymmetricPowerDeduction.RI × ℝ} (h : c ∈ tensorReal P Q) : ∃ a ∈ P, ∃ b ∈ Q, c.2 = a.2 + b.2 := by
  have h' : (c : WeilDeligneTheory.locR.Irr × ℝ) ∈ Multiset.bind (P : Multiset (WeilDeligneTheory.locR.Irr × ℝ)) (fun a =>
      Multiset.bind (Q : Multiset (WeilDeligneTheory.locR.Irr × ℝ)) fun b =>
      Multiset.map (fun c => (c, a.2 + b.2)) (WeilDeligneTheory.locR.ten a.1 b.1)) := h
  obtain ⟨a, ha, h''⟩ := Multiset.mem_bind.1 h'
  obtain ⟨b, hb, h3⟩ := Multiset.mem_bind.1 h''
  obtain ⟨c', -, rfl⟩ := Multiset.mem_map.1 h3
  exact ⟨a, ha, b, hb, rfl⟩

theorem rat_not_complex (w : InfinitePlace ℚ) : ¬ w.IsComplex := by
  rw [InfinitePlace.not_isComplex_iff_isReal, Subsingleton.elim w Rat.infinitePlace]
  exact Rat.isReal_infinitePlace

theorem exists_deg (hLLC : LocalCorrespondence.LLC) (x : LocalCorrespondence.LF) (m : ℕ) : ∃ w : x.W, LocalCorrespondence.LF.deg w = -(m : ℤ) := by
  obtain ⟨Φ, hΦ⟩ := (hLLC.2.1.1 x).2.2
  refine ⟨Φ ^ m, ?_⟩
  simp only [LocalCorrespondence.LF.deg] at hΦ ⊢
  rw [SubgroupClass.coe_pow, Prod.pow_snd, toAdd_pow, hΦ]; simp

theorem tr_mul_of_dual {F : Type} [Field F] [NumberField F] (φ ψ : Fam F) (hd : Dual φ ψ) (h1 : φ.n = 1)
    (v : RamanujanSelberg.Pl F) (w : (lf v).W) : (φ.fin v).tr w * (ψ.fin v).tr w = 1 := by
  obtain ⟨h, hv, -⟩ := hd
  have key : ∀ (n m : ℕ) (h : n = m) (V : WD (lf v) n) (U : WD (lf v) m), n = 1 →
      (h ▸ V : WD (lf v) m).IsDual U → V.tr w * U.tr w = 1 := by
    intro n m h V U h1 hD
    subst h; subst h1
    obtain ⟨B, -, hB⟩ := hD
    have e := congrFun (congrFun (hB w) 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at e
    have hB0 : (B : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ≠ 0 := by
      intro h0
      have := B.isUnit.map Matrix.detMonoidHom
      simp [h0] at this
    simp only [LocalCorrespondence.WD.tr, Matrix.trace_fin_one]
    have e' : (V.ρ w 0 0 * U.ρ w 0 0) * (B : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 * (B : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
      rw [one_mul]; linear_combination e
    exact mul_right_cancel₀ hB0 e'
  exact key _ _ h _ _ h1 (hv v)

section
variable {F : Type} [Field F] [NumberField F]
variable (hM : Main) (hOps : Ops) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
include hM hOps hL

theorem hasDat_of_ofForm {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) : HasDat φ (cuspFormDatum f) := by
  have := ((hM.comp a ε r hL F (single f) (fun _ => sph_of_ofForm h)).2 φ
    ((ofSum_single_iff hOps hL f φ).2 h)).2.1
  rwa [datS_single] at this

theorem dat_mul_star (η g : RamanujanSelberg.Form F) (hη : Sph η.φ) (hη1 : η.n = 1) (hg : Sph g.φ)
    (hgs : EqAtAlmostAllPlaces (cuspFormDatum g) (star (cuspFormDatum η))) : EqAtAlmostAllPlaces (cuspFormDatum η * cuspFormDatum g) 1 := by
  obtain ⟨c, hc⟩ := exists_ofForm hM hOps hL hη
  obtain ⟨c', hd⟩ := ((hOps.1 a ε r hL F F).1 c c).2.1
  have hc' : OfForm r g c' := (hM.compTw a ε r hL F η g c c' hc hg).1 hd hgs
  have hD1 := hasDat_of_ofForm hM hOps hL hc
  have hD2 := hasDat_of_ofForm hM hOps hL hc'
  have hn : c.n = 1 := by obtain ⟨h, -⟩ := hc; rw [← h, hη1]
  unfold EqAtAlmostAllPlaces
  filter_upwards [hD1, hD2] with v h1 h2 m hm
  obtain ⟨w, hw⟩ := exists_deg hM.llc (lf v) m
  rw [Pi.mul_apply, Pi.mul_apply, ← h1 w m hw hm, ← h2 w m hw hm, Pi.one_apply, Pi.one_apply]
  exact tr_mul_of_dual c c' hd hn v w

theorem rank_twist (τ η τ' : RamanujanSelberg.Form F) (hτ : Sph τ.φ) (hη : Sph η.φ) (hη1 : η.n = 1) (hτ' : Sph τ'.φ)
    (hae : EqAtAlmostAllPlaces (cuspFormDatum τ') (cuspFormDatum τ * cuspFormDatum η)) (v0 : RamanujanSelberg.Pl F) : τ'.n = τ.n := by
  obtain ⟨φ, hφ⟩ := exists_ofForm hM hOps hL hτ
  obtain ⟨c, hc⟩ := exists_ofForm hM hOps hL hη
  obtain ⟨ζ, hζ⟩ := ((hOps.1 a ε r hL F F).1 φ c).1
  have h := (hM.compTw a ε r hL F τ τ' φ ζ hφ hτ').2 η c hη1 hc hζ hae
  obtain ⟨h1, -⟩ := h
  obtain ⟨h2, -⟩ := hφ
  obtain ⟨h3, -⟩ := hc
  have := (hζ.1 v0).1
  rw [h1, this, ← h2, ← h3, hη1, mul_one]
end
end ArtinGaloisProofs.BaseChangeGaloisConductor
