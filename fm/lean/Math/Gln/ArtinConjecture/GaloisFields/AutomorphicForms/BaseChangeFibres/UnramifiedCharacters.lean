import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFibres
open ArtinGalois ArtinGalois.Par
open LocalCorrespondence (WD)

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem deg_mul' (w w' : x.W) : LocalCorrespondence.LF.deg (w * w') = LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w' := rfl

def unramifiedCharacter (z : ℂˣ) : x.W →* ℂˣ where
  toFun w := z ^ (-LocalCorrespondence.LF.deg w)
  map_one' := by
    show z ^ (-(0 : ℤ)) = 1
    simp
  map_mul' w w' := by rw [deg_mul', neg_add, zpow_add]

theorem unramifiedCharacter_zero (z : ℂˣ) (w : x.W) (h : LocalCorrespondence.LF.deg w = 0) : unramifiedCharacter z w = 1 := by
  show z ^ (-LocalCorrespondence.LF.deg w) = 1
  simp [h]

theorem unramifiedCharacter_frob (z : ℂˣ) {Φ : x.W} (h : LocalCorrespondence.LF.deg Φ = -1) : unramifiedCharacter z Φ = z := by
  show z ^ (-LocalCorrespondence.LF.deg Φ) = z
  simp [h]

def eig (V : WD x n) (μ : x.W →* ℂˣ) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ w, LinearMap.ker (V.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin

theorem mem_eig {V : WD x n} {μ : x.W →* ℂˣ} {a : Fin n → ℂ} :
    a ∈ eig V μ ↔ ∀ w, V.ρ w *ᵥ a = (μ w : ℂ) • a := by
  simp [eig, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.smul_mulVec, sub_eq_zero]

theorem mult_eq (V : WD x n) (μ : x.W →* ℂˣ) : mult V μ = Module.finrank ℂ (eig V μ) := rfl

theorem sum_mult_le {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ} (hs : ∀ i, s i = 0)
    {U : WD x n} (h : WD.IsSum V s U) (μ : x.W →* ℂˣ) : ∑ i, mult (V i) μ ≤ mult U μ := by
  obtain ⟨hn, j, hj, he⟩ := h
  have hr : ∀ i w, U.ρ w * j i = j i * (V i).ρ w := fun i w => by
    rw [(he i).2 w]; simp [hs i, LocalCorrespondence.LF.nrm]
  set J : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    ∑ i, (j i).mulVecLin.comp (LinearMap.proj i)
  have hJa : ∀ a, J a = ∑ i, j i *ᵥ a i := fun a => by simp [J, LinearMap.sum_apply]
  have hsur : Function.Surjective J := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hj]
    refine iSup_le fun i => ?_
    rintro _ ⟨b, rfl⟩
    refine ⟨Pi.single i b, ?_⟩
    rw [hJa, Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have hdim : Module.finrank ℂ (∀ i, Fin (d i) → ℂ) = Module.finrank ℂ (Fin n → ℂ) := by
    simp [Module.finrank_pi_fintype, hn]
  have hinj : Function.Injective J := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsur
  let emb : (∀ i, eig (V i) μ) →ₗ[ℂ] (∀ i, Fin (d i) → ℂ) :=
    LinearMap.pi fun i => (eig (V i) μ).subtype.comp (LinearMap.proj i)
  have hmem : ∀ a, J (emb a) ∈ eig U μ := by
    intro a
    rw [mem_eig]
    intro w
    rw [hJa, Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_mulVec, hr i w, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    exact congrArg (j i *ᵥ ·) (mem_eig.1 (a i).2 w)
  have hi : Function.Injective ((J.comp emb).codRestrict (eig U μ) hmem) := fun a b hab =>
    funext fun i => Subtype.ext (congrFun (hinj (congrArg Subtype.val hab)) i)
  have := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at this
  simpa [mult_eq] using this

theorem eig_le (V : WD x n) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) (z : ℂˣ) :
    eig V (unramifiedCharacter z) ≤ Module.End.eigenspace (V.ρ Φ).mulVecLin (z : ℂ) := by
  intro a ha
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, mem_eig.1 ha Φ, unramifiedCharacter_frob z hΦ]

theorem sum_unramifiedCharacter_le (V : WD x n) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : Finset ℂˣ) :
    ∑ z ∈ s, mult V (unramifiedCharacter z) ≤ n := by
  have hind : iSupIndep fun z : s => eig V (unramifiedCharacter (z : ℂˣ)) :=
    (((Module.End.eigenspaces_iSupIndep (V.ρ Φ).mulVecLin).comp
      (f := fun z : s => ((z : ℂˣ) : ℂ)) (Units.val_injective.comp Subtype.val_injective))).mono
      fun z => eig_le V hΦ _
  let g : (∀ z : s, eig V (unramifiedCharacter (z : ℂˣ))) →ₗ[ℂ] (Fin n → ℂ) :=
    ∑ z : s, (eig V (unramifiedCharacter (z : ℂˣ))).subtype.comp (LinearMap.proj z)
  have hg : Function.Injective g := by
    refine LinearMap.ker_eq_bot'.2 (fun a ha => funext fun z => Subtype.ext ?_) |> LinearMap.ker_eq_bot.1
    have h := (iSupIndep_iff_finset_sum_eq_zero_imp_eq_zero _).1 hind Finset.univ (fun z => (a z : Fin n → ℂ))
      (fun z _ => (a z).2) (by simpa [g, LinearMap.sum_apply] using ha) z (Finset.mem_univ z)
    exact h
  have := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_pi_fintype, Module.finrank_fin_fun] at this
  rwa [← Finset.sum_coe_sort]

theorem finrank_iSup_le' {ι : Type} (s : Finset ι) (p : ι → Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ (⨆ i ∈ s, p i : Submodule ℂ (Fin n → ℂ)) ≤ ∑ i ∈ s, Module.finrank ℂ (p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.iSup_insert, Finset.sum_insert hj]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem unr_full (V : WD x n) (hV : V.Unr) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    ∃ s : Finset ℂˣ, n ≤ ∑ z ∈ s, mult V (unramifiedCharacter z) := by
  set f := (V.ρ Φ).mulVecLin
  have hu : IsUnit (V.ρ Φ) := (Group.isUnit Φ).map V.ρ
  have hev : ∀ z : ℂ, Module.End.eigenspace f z ≠ ⊥ → z ≠ 0 := by
    rintro _ h rfl
    refine h (Submodule.eq_bot_iff _ |>.2 fun a ha => ?_)
    rw [Module.End.mem_eigenspace_iff, zero_smul] at ha
    exact Matrix.mulVec_injective_iff_isUnit.2 hu (ha.trans (Matrix.mulVec_zero _).symm)
  have hle : ∀ z : ℂˣ, Module.End.eigenspace f (z : ℂ) ≤ eig V (unramifiedCharacter z) := by
    intro z a ha
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at ha
    have h0 : ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w *ᵥ a = a := by
      intro w hw
      have h : a ∈ V.inv := hV.2 ▸ Submodule.mem_top
      simp only [WD.inv, Submodule.mem_iInf] at h
      simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] using h w hw
    let T : Subgroup x.W :=
      { carrier := {w | V.ρ w *ᵥ a = ((unramifiedCharacter z w : ℂˣ) : ℂ) • a}
        one_mem' := by simp
        mul_mem' := fun {p q} hp hq => by
          simp only [Set.mem_setOf_eq] at hp hq ⊢
          rw [map_mul, ← Matrix.mulVec_mulVec, hq, Matrix.mulVec_smul, hp, smul_smul, map_mul, Units.val_mul, mul_comm]
        inv_mem' := fun {p} hp => by
          simp only [Set.mem_setOf_eq] at hp ⊢
          have e : V.ρ p⁻¹ *ᵥ (V.ρ p *ᵥ a) = a := by
            rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
          rw [hp, Matrix.mulVec_smul] at e
          rw [map_inv (unramifiedCharacter z) p, Units.val_inv_eq_inv_val, eq_inv_smul_iff₀ (Units.ne_zero _)]
          exact e }
    rw [mem_eig]
    intro w
    show w ∈ T
    have hd : LocalCorrespondence.LF.deg (w * Φ ^ LocalCorrespondence.LF.deg w) = 0 := by
      show Multiplicative.toAdd ((w.1.2) * (Φ.1.2) ^ LocalCorrespondence.LF.deg w) = 0
      rw [toAdd_mul, toAdd_zpow]
      show LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w • LocalCorrespondence.LF.deg Φ = 0
      rw [hΦ]; simp
    have hT : w * Φ ^ LocalCorrespondence.LF.deg w ∈ T := by
      show _ = _
      rw [h0 _ hd, unramifiedCharacter_zero z _ hd, Units.val_one, one_smul]
    have hΦT : Φ ∈ T := by
      show _ = _
      rw [unramifiedCharacter_frob z hΦ, ha]
    simpa using T.mul_mem hT (T.inv_mem (T.zpow_mem hΦT (LocalCorrespondence.LF.deg w)))
  have hss : ⨆ z : ℂ, Module.End.eigenspace f z = ⊤ := by
    rw [← (V.ss Φ).iSup_eigenspace_eq_top]
  have hfin : {z : ℂ | Module.End.eigenspace f z ≠ ⊥}.Finite := Module.End.finite_hasEigenvalue f
  have hS : ({z : ℂˣ | Module.End.eigenspace f (z : ℂ) ≠ ⊥} : Set ℂˣ).Finite :=
    hfin.preimage Units.val_injective.injOn
  refine ⟨hS.toFinset, ?_⟩
  have htop : ⨆ z ∈ hS.toFinset, eig V (unramifiedCharacter z) = ⊤ := by
    rw [eq_top_iff, ← hss]
    refine iSup_le fun z => ?_
    by_cases hz : Module.End.eigenspace f z = ⊥
    · simp [hz]
    · exact (hle (Units.mk0 z (hev z hz))).trans (le_iSup₂_of_le (f := fun z _ => eig V (unramifiedCharacter z)) (Units.mk0 z (hev z hz))
        (hS.mem_toFinset.2 hz) le_rfl)
  calc n = Module.finrank ℂ (⊤ : Submodule ℂ (Fin n → ℂ)) := by simp
    _ ≤ _ := by
      rw [← htop]
      exact finrank_iSup_le' _ _

theorem character_unramified_of_tensor_unramified {l : ℕ} {V : WD x n} {V' : WD x 1} {U : WD x l} (hn : 0 < n) (hV : V.Unr) (hU : U.Unr)
    (h : WD.IsTensorProductWD V V' U) : V'.Unr := by
  obtain ⟨hl, t, hsp, ht⟩ := h
  have hlin : ∀ b : Fin 1 → ℂ, b = b 0 • fun _ => (1 : ℂ) := fun b => funext fun i => by
    simp [Subsingleton.elim i 0]
  have hsur : Function.Surjective (t.flip fun _ => (1 : ℂ)) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    refine ⟨b 0 • a, ?_⟩
    conv_rhs => rw [hlin b]
    simp
  have hinj : Function.Injective (t.flip fun _ => (1 : ℂ)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hl])).2 hsur
  have hcancel : ∀ b b' : Fin 1 → ℂ, (∀ a, t a b = t a b') → b = b' := by
    intro b b' h
    let a : Fin n → ℂ := Pi.single ⟨0, hn⟩ 1
    have e : b 0 • a = b' 0 • a := hinj (by
      have := h a
      rw [hlin b, hlin b'] at this
      simpa using this)
    have := congrFun e ⟨0, hn⟩
    rw [hlin b, hlin b', show b 0 = b' 0 by simpa [a] using this]
  refine ⟨?_, eq_top_iff.2 fun b _ => ?_⟩
  · refine Matrix.ext_of_mulVec_single fun i => hcancel _ _ fun a => ?_
    have := (ht a (Pi.single i 1)).1
    rw [hU.1, hV.1, Matrix.zero_mulVec, Matrix.zero_mulVec, map_zero, LinearMap.zero_apply, zero_add] at this
    rw [← this, Matrix.zero_mulVec, map_zero]
  · simp only [WD.inv, Submodule.mem_iInf]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero, Matrix.one_mulVec]
    refine hcancel _ _ fun a => ?_
    have hfix : ∀ {k : ℕ} (U : WD x k), U.Unr → ∀ c, U.ρ w *ᵥ c = c := by
      intro k U hU c
      have h : c ∈ U.inv := hU.2 ▸ Submodule.mem_top
      simp only [WD.inv, Submodule.mem_iInf] at h
      simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] using h w hw
    have := (ht a b).2 w
    rw [hfix U hU, hfix V hV] at this
    exact this.symm

end ArtinGaloisProofs.BaseChangeFibres
