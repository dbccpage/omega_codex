import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.GammaData
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.g1true
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem val_dia_eq_diagonal (z : (RamanujanSelberg.Ad F)ˣ) :
    (RamanujanSelberg.blockScalarDiagonal n z : RamanujanSelberg.G F n).val = Matrix.diagonal fun _ => (z : RamanujanSelberg.Ad F) := by
  show Matrix.diagonal _ = _
  congr 1
  funext a
  rw [if_pos a.2]

theorem scalarMatrix_comm (z : (RamanujanSelberg.Ad F)ˣ) (g : RamanujanSelberg.G F n) : g * RamanujanSelberg.blockScalarDiagonal n z = RamanujanSelberg.blockScalarDiagonal n z * g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_dia_eq_diagonal]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

theorem mul_dia_comm (v : RamanujanSelberg.Pl F) (ϖ : (v.adicCompletion F)ˣ) (g : GL (Fin n) (v.adicCompletion F)) :
    g * RamanujanSelberg.blockScalarDiagonal n ϖ = RamanujanSelberg.blockScalarDiagonal n ϖ * g := by
  have hd : (RamanujanSelberg.blockScalarDiagonal n ϖ : GL (Fin n) (v.adicCompletion F)).val = Matrix.diagonal fun _ => (ϖ : v.adicCompletion F) := by
    show Matrix.diagonal _ = _
    congr 1
    funext a
    rw [if_pos a.2]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hd]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

theorem emb_scalar {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B) (a : Aˣ) :
    ∃ z : Bˣ, RamanujanSelberg.emb ι (RamanujanSelberg.blockScalarDiagonal n a) = (RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) B) := by
  have key : ∀ x y : A, x * y = 1 → (1 + ι (x - 1)) * (1 + ι (y - 1)) = 1 := by
    intro x y h
    have e : (x - 1) + (y - 1) + (x - 1) * (y - 1) = 0 := by linear_combination h
    have e' := congrArg ι e
    rw [map_add, map_add, map_mul, map_zero] at e'
    linear_combination e'
  refine ⟨⟨1 + ι (a.val - 1), 1 + ι (a.inv - 1), key _ _ a.val_inv, key _ _ a.inv_val⟩, Units.ext ?_⟩
  ext i j
  show (1 + ((Matrix.diagonal fun x : Fin n => if x.val < n then (a : A) else 1) - 1).map ι) i j =
    Matrix.diagonal (fun x : Fin n => if x.val < n then (1 + ι ((a : A) - 1) : B) else 1) i j
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h, Matrix.one_apply_ne]

theorem sat_prod_eq {φ : RamanujanSelberg.G F n → ℂ} {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a)
    (ϖ : (v.adicCompletion F)ˣ) (hϖ : RamanujanSelberg.Unif v ϖ) (z : (RamanujanSelberg.Ad F)ˣ)
    (hz : RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ) = (RamanujanSelberg.blockScalarDiagonal n z : RamanujanSelberg.G F n)) (g : RamanujanSelberg.G F n) :
    φ (RamanujanSelberg.blockScalarDiagonal n z * g) = a.prod * φ g := by
  have e := h.2.2 ϖ hϖ n le_rfl g
  set t : GL (Fin n) (v.adicCompletion F) := RamanujanSelberg.blockScalarDiagonal n ϖ with ht
  set t' : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n := (t : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n) with ht'
  have horb : MulAction.orbit (RamanujanSelberg.KO v n) t' = {t'} := by
    apply Set.Subset.antisymm
    · rintro x ⟨c, rfl⟩
      show ((((c : GL (Fin n) (v.adicCompletion F)) * t : GL (Fin n) (v.adicCompletion F))) :
        GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n) = t'
      rw [ht', QuotientGroup.eq, mul_dia_comm, _root_.mul_inv_rev, ht, mul_inv_cancel_left]
      exact inv_mem c.2
    · exact Set.singleton_subset_iff.2 (MulAction.mem_orbit_self _)
  have hout : ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v t'.out) = φ (g * RamanujanSelberg.blockScalarDiagonal n z) := by
    intro g
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) t
    rw [ht', hc, map_mul, ← mul_assoc, h.2.1 _ c.2, hz]
  have hh : RamanujanSelberg.hecke v t φ g = φ (g * RamanujanSelberg.blockScalarDiagonal n z) := by
    rw [RamanujanSelberg.hecke, horb, finsum_mem_singleton, hout]
  rw [hh, scalarMatrix_comm] at e
  rw [e]
  have hc := h.1
  subst hc
  simp [Multiset.esymm, Multiset.powersetCard_self]

variable {k : Fld} [NumberField k] [IsCMField k]

omit [IsCMField k] in
theorem unifEx (v : RamanujanSelberg.Pl k) : ∃ ϖ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h0 : (π : v.adicCompletion k) ≠ 0 := by
    intro h
    have := v.valuedAdicCompletion_eq_valuation' π
    rw [h, map_zero, hπ] at this
    exact WithZero.exp_ne_zero this.symm
  refine ⟨Units.mk0 _ h0, ?_⟩
  show Valued.v (π : v.adicCompletion k) = _
  rw [v.valuedAdicCompletion_eq_valuation' π, hπ]

theorem satAt_card (Tw : Tower2 k) {e : ℕ} {t : Tw.Dat} (ht : t ∈ Tw.Floor e) (w : RamanujanSelberg.Pl k) (hw : w ∉ Tw.S) :
    (satAt Tw t w).card = Tw.N := by
  obtain ⟨f, hf⟩ := ht
  rw [satAt, dif_pos hw, (hf.2.2.1 ⟨w, hw⟩).1, hf.1.1]

theorem prod_sameFam (Tw : Tower2 k) {e : ℕ} {t t' : Tw.Dat} (h : SameFam Tw e t t') (w : RamanujanSelberg.Pl k)
    (hw : w ∉ Tw.S) : (satAt Tw t w).prod = (satAt Tw t' w).prod := by
  obtain ⟨f, f', hf, hf', hm, hm', ⟨ω, hc, hc'⟩, -⟩ := h
  obtain ⟨ϖ, hϖ⟩ := unifEx w
  have key : ∀ (g : RamanujanSelberg.Form k) (s : Tw.Dat), HasCentralCharacter₂ g ω → Tw.Member e s g → g.n = Tw.N →
      ∀ z : (RamanujanSelberg.Ad k)ˣ, RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal Tw.N ϖ) = (RamanujanSelberg.blockScalarDiagonal Tw.N z : RamanujanSelberg.G k Tw.N) →
      (satAt Tw s w).prod = ω z := by
    intro g s hcg hmg hn z hz
    rw [← hn] at hz
    obtain ⟨x, hx⟩ : ∃ x, g.φ x ≠ 0 := by
      by_contra hne
      push Not at hne
      exact g.cusp.ne (funext hne)
    rw [satAt, dif_pos hw]
    exact mul_right_cancel₀ hx ((sat_prod_eq (hmg.2.2.1 ⟨w, hw⟩) ϖ hϖ z hz x).symm.trans (hcg z x))
  obtain ⟨z, hz⟩ : ∃ z : (RamanujanSelberg.Ad k)ˣ, RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal Tw.N ϖ) = (RamanujanSelberg.blockScalarDiagonal Tw.N z : RamanujanSelberg.G k Tw.N) :=
    emb_scalar _ ϖ
  rw [key f t hc hm hf z hz, key f' t' hc' hm' hf' z hz]

end ArtinGaloisProofs.g1true
