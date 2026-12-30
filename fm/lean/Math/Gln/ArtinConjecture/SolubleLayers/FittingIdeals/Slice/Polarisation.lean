import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.FrobeniusPolynomials
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Rigidity
namespace ArtinSoluble.R.Nine
open Polynomial Iwasawa IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} {Y : Slice D} (M : MainRep Y)
  {ρ : MatRep D.GK (ZMod p) M.A} {κ : Type} [Field κ] [Algebra M.A κ]

def SameFrob (ρ : MatRep D.GK (ZMod p) M.A) : Prop :=
  ∀ w ∉ D.pR, D.Good w → w.IsDeep D.K → ∀ φ : D.GK, w.IsFrob D.K φ → (ρ φ).charpoly = (M.ρ φ).charpoly

theorem spans_tw (h : Spans κ ρ) (b : Bool) : Spans κ (tw ρ b) :=
  span_of_smul (.refl κ _) h fun g => ⟨g, _, ((D.branch M.A b g * D.halfEps M.A g).isUnit.map (algebraMap M.A κ)).ne_zero, by
    ext; simp [tw, mul_assoc, -algebraMap_smul]⟩

noncomputable def flip : MatRep D.GK (ZMod p) M.A := M.ρ.dual.conj D.c fun _ => D.conj_mem_K D.c_mem_F

theorem flip_apply (g : D.GK) : flip M g = (M.ρ (D.cK g)⁻¹).transpose := rfl

theorem isRep_flip : (flip M).IsRep M.A D.pR := 
  M.isRep.dual.conj D.c (fun _ => D.conj_mem_K D.c_mem_F) (D.conjStable_basePlaces.mem_of_c_smul D.isGoodModulus_basePlaces.stable)

theorem clFlip_toCl (hS : IsStable D.K S) (hc : D.CStable S) (g : D.GK) : D.clFlip hS hc (toCl _ S g) = toCl _ S (D.cK g)⁻¹ := rfl

theorem clFlip_comp (hS : IsStable D.K S) (hc : D.CStable S) : (D.clFlip hS hc).comp (D.clFlip hS hc) = .id _ := by
  ext x
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ x
  obtain ⟨n, hn⟩ : ∃ n : D.GK, ↑n = D.c * D.c := ⟨⟨_, (D.mem_Kω.mp (D.K1_le_Kω (D.N_le_K1 D.c_sq))).1⟩, rfl⟩
  change D.clFlip hS hc (D.clFlip hS hc (toCl _ S g)) = toCl _ S g
  rw [clFlip_toCl, clFlip_toCl, show (D.cK (D.cK g)⁻¹)⁻¹ = n * g * n⁻¹ from Subtype.ext (by simp [hn, mul_assoc])]
  simp

theorem xi_flip (t : Bool) (hS : D.IsGoodModulus S) (hc : D.CStable S) :
    Associated (xi (tw M.ρ false) (D.side t) S) (push M.A (D.clFlip hS.stable hc) (xi (tw (flip M) false) (D.side t) S)) := by
  have := System.zpFinite hS.toIsLevel
  let B := Iwasawa M.A (Cl D.K.toSubgroup S)
  have : CA.IsCNL B := {}
  have hr : ∀ {ρ : MatRep D.GK (ZMod p) M.A}, ρ.IsRep M.A D.pR → (tw ρ false).IsRep M.A S := fun h => (isRep_tw M h false).mono (pR_subset_of_isGoodModulus hS)
  have : IsLocalHom (push M.A (D.clFlip hS.stable hc)).toRingHom := ⟨(isLocalHom_push (p := p) _).1⟩
  have h1 := (isRep_twistBy (hr (isRep_flip M)) hS.toIsLevel).selmerDetGenerator_localHom (.tilde (Main.side_le D t) hS.toIsLevel)
    (push M.A (D.clFlip hS.stable hc)).toRingHom
  have h2 := D.XiTilde_univ (hr (isRep_flip M)) hS t false
  rw [Setting.univ, show (tw (flip M) false).twist (D.branch M.A false) = tw (flip M) false from MonoidHom.ext fun g => by simp] at h2
  have h3 := Selmer.XiTilde_conj_tate (odd D) (Main.side_le D t) hS.toIsLevel (isRep_twistBy (hr M.isRep) hS.toIsLevel)
    (c := D.c) (by simpa using D.c_notMem_E)
    (fun x => ⟨fun hx => by simpa [mul_assoc] using D.conj_mem_K (inv_mem D.c_mem_F) hx, D.conj_mem_K D.c_mem_F⟩)
    fun w => ⟨hc.mem_of_c_smul hS.stable w, hc w⟩
  rw [xi, xi, ← h2, ← h3]
  refine .trans (.of_eq (congrArg (fun r : MatRep D.GK (ZMod p) B => r.XiTilde B (D.side t) S) ?_)) h1
  refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
  change (epsChar _ B B (D.cK g) : B) * (tw M.ρ false).twistBy (toCl _ S) (D.cK g)⁻¹ j i = push M.A _ _
  rw [MatRep.twistBy_apply, MatRep.twistBy_apply, map_mul, push_of, AlgHom.commutes, clFlip_toCl, mul_left_comm,
    epsChar_eq (PComplete.mem_maximalIdeal p B) ((algebraMap M.A B).comp (algebraMap ℤ_[p] M.A)),
    Algebra.algebraMap_self_apply, RingHom.comp_apply, ← map_mul]
  refine congrArg _ (congrArg _ ?_)
  have e : eps p (D.cK g) * D.sqrtEps (D.cK g)⁻¹ = D.sqrtEps g := by
    rw [← D.sqrtEps_spec.1, map_inv, pow_two, mul_inv_cancel_right, D.sqrtEps_eq_iff]; simp
  simp only [tw, MatRep.twist_apply, Setting.branch_false, MonoidHom.one_apply, Units.val_one, one_smul, Matrix.smul_apply,
    smul_eq_mul, Setting.coe_halfEps, flip_apply, Matrix.transpose_apply, ← e, Units.val_mul, map_mul, mul_assoc, one_mul]

variable (hY : Y.Laws)
include hY

theorem spans [FaithfulSMul M.A κ] : Spans κ M.ρ := by
  obtain ⟨g, hg, h⟩ := exists_gram_V₀ D
  refine eq_top_mono (Submodule.span_mono (Set.range_comp_subset_range g _)) (Gram.span_eq_top _ (Ne.isUnit ?_))
  refine Eq.trans_ne ?_ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective M.A κ)).mpr (gram_ne_zero M hY hg h))
  rw [RingHom.map_det]
  congr 1; ext i k
  simp [Gram.gram, AddMonoidHom.map_trace, Matrix.map_mul]

theorem exists_setup {σ : Type} [Fintype σ] (h : σ → M.A[X]) (hm : ∀ s, (h s).Monic) (e : σ → M.A) (he : ∀ s, e s * e s = 1)
    (hres : ∀ s, ∃ k : ℕ, (h s).map (residue M.A) = (X - C (residue M.A (e s))) ^ k) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra M.A κ), IsAlgClosed κ ∧ FaithfulSMul M.A κ ∧
      ∀ (ι : Type) [Subsingleton ι] (w : ι → Marked p), (∀ i, (w i).IsDeep D.K ∧ (w i).w ∈ D.pR) →
      ∀ s s' (δ α : κ), aeval δ (h s) = 0 → aeval α (h s') = 0 →
      ∃ (P : Point D M.A κ D.pR (⋃ i, (w i).w.prime D.K)) (g : D.GK), eps p g = 1 ∧ D.toΓ g ≠ 1 ∧
        (∀ ρ, ρ.IsRep M.A D.pR → SameFrob M ρ → ∀ b, ∃ ℓ, IsLineMat 1 (spec (tw ρ b) P.f g) ℓ 0 0) ∧
        ∀ i, δ * algebraMap M.A κ (e s) * P.f (of M.A (cl _ P.S (w i).τ)) = 1 ∧
          α * algebraMap M.A κ (e s') * P.f (of M.A (cl _ P.S (w i).φ)) = 1 := by
  obtain ⟨g, h1, ⟨v, hv, hg, hd, hφ⟩, hsep⟩ := exists_separable M hY
  obtain ⟨κ, _, _, _, _, hκ⟩ := exists_field p M.p_mem (σ := Option σ) (·.elim (M.ρ g).charpoly h)
    (by rintro (_ | s); exacts [Matrix.charpoly_monic _, hm s]) (·.elim 1 e) (by rintro (_ | s); exacts [mul_one 1, he s])
    (by
      rintro (_ | s)
      exacts [⟨p, by rw [Option.elim_none, ← Matrix.charpoly_map, ← MatRep.map_apply, M.residual, permutationModuleBar_K1 D _ h1]; simp [Matrix.charpoly_one]⟩, hres s])
  refine ⟨κ, _, _, ‹_›, ‹_›, fun ι _ w hw s s' δ α hδ hα => ?_⟩
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero κ (M.ρ g).charpoly (by simp [Matrix.charpoly_degree_eq_dim, NeZero.ne p])
  obtain ⟨P, g', hram, he, hΓ, hχ, hP⟩ := exists_point hκ D.isGoodModulus_basePlaces w (hw · |>.1) (hw · |>.2) ⟨some s, δ, hδ, rfl⟩
    ⟨some s', α, hα, rfl⟩ (β := β) ⟨none, β, hβ, by simp⟩ (eps_frob hd hφ) ((D.good_iff hg.1 hφ).mp hg).2
  refine ⟨P, g', he, hΓ, fun ρ hρ hs b => ?_, hP⟩
  have : ((tw ρ b g').map (algebraMap M.A κ)).charpoly = (M.ρ g).charpoly.map (algebraMap M.A κ) := by
    rw [← mul_inv_cancel_left g g', map_mul, (isRep_tw M hρ b).ramKer D.isGoodModulus_basePlaces.stable (g := g⁻¹ * g') hram, mul_one,
      tw_apply M b (eps_frob hd hφ), Main.branch_eq_one D b (D.K1_le_Kω h1), Units.val_one, one_smul, Matrix.charpoly_map, hs v hv hg hd g hφ]
  rw [P.spec_eq]
  exact exists_line (this ▸ hsep κ _ (FaithfulSMul.algebraMap_injective _ _)) (by rwa [this, IsRoot, eval_map]) hχ

theorem sameFrob_flip : SameFrob M (flip M) := by
  intro w hw hg hd φ hφ
  obtain ⟨hg', hd'⟩ := good_deep_smul ⟨hg, hd⟩ D.c_mem_F
  rw [flip_apply, Matrix.charpoly_transpose]
  refine charpoly_eq_of_inverse (N := M.ρ (D.cK φ)) (by rw [← map_mul, inv_mul_cancel, map_one])
    (c := algebraMap Y.Λ M.A ((Y.H w).coeff p)) ?_
  rw [← reflect_charpolyRev, charpolyRev_frob M hY hw hg hd hφ, reflect_map, ZMod.card, hY.H_c w hw, Polynomial.map_mul, map_C,
    charpolyRev_frob M hY (mt (D.conjStable_basePlaces.mem_of_c_smul D.isGoodModulus_basePlaces.stable w) hw) hg' hd']
  exact hφ.conj fun x => ⟨fun hx => by simpa [mul_assoc] using D.conj_mem_K (inv_mem D.c_mem_F) hx, D.conj_mem_K D.c_mem_F⟩

theorem main_flip (t : Bool) (hS : D.IsGoodModulus S) :
    Associated (mapCoeff _ (algebraMap Y.Λ M.A) (Y.Θ t false S)) (xi (tw (flip M) false) (D.side t) S) := by
  refine main_good_of M hY t false (isRep_flip M) (sameFrob_flip M hY) (fun S hl hc => ?_) hS
  have hS := hl.toIsGoodModulus
  have h := ((main_good M hY t false hS).trans (xi_flip M t hS hc)).map (push M.A (D.clFlip hS.stable hc))
  rw [push_push, clFlip_comp, push_id, push_mapCoeff] at h
  exact ((hY.Z5 t S hS hc).map (mapCoeff _ (algebraMap Y.Λ M.A))).trans h

theorem trace_conjugate_eq_trace_inv (x : D.GK) : (M.ρ (D.cK x)).trace = (M.ρ x⁻¹).trace := by
  obtain ⟨κ, _, _, -, _, hκ⟩ := exists_setup M hY (σ := Unit) (fun _ => X - C 1) (fun _ => monic_X_sub_C _) 1 (by simp) fun _ => ⟨1, by simp⟩
  have inj := FaithfulSMul.algebraMap_injective M.A κ
  have := charZero_of_injective_algebraMap inj
  obtain ⟨P, g, hg, hΓ, hl, -⟩ := hκ Empty Empty.elim (·.elim) () () 1 1 (by simp) (by simp)
  obtain ⟨ℓ, hℓ⟩ := hl _ M.isRep (fun _ _ _ _ _ _ => rfl) false
  obtain ⟨ℓ', hℓ'⟩ := hl _ (isRep_flip M) (sameFrob_flip M hY) false
  have hs : Spans κ (flip M) := span_of_smul (Matrix.transposeLinearEquiv _ _ κ κ) (spans M hY) fun g => by
    obtain ⟨y, hy⟩ : ∃ y, D.cK y = g⁻¹ := ⟨⟨_, D.conj_mem_K (inv_mem D.c_mem_F) g⁻¹.2⟩, Subtype.ext (by simp [mul_assoc])⟩
    exact ⟨y, 1, one_ne_zero, by rw [flip_apply, hy, inv_inv, one_smul]; rfl⟩
  have h := inj (P.trace_eq (by simp) (Main.side_le D false) (isRep_tw M (isRep_flip M) false) (isRep_tw M M.isRep false)
    (spans_tw M hs false) (spans_tw M (spans M hY) false) hg hΓ hℓ' hℓ
    (fun T hT => (main_flip M hY false hT).symm.trans (main_good M hY false false hT)) x⁻¹)
  simp only [tw, MatRep.twist_apply, Matrix.trace_smul, smul_eq_mul, Units.mul_right_inj] at h
  rwa [flip_apply, map_inv D.cK, inv_inv, Matrix.trace_transpose] at h

end ArtinSoluble.R.Nine
