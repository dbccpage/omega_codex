import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.HeckeCharacters
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.X.D9.InducedApproximants
open Filter hiding mem_sup
open Polynomial NumberField Topology Main
open Main.LayerFamilies (mem_sup step_neg)
open ArtinGalois.Fam (Datum F0 SatAt)
open ArtinGalois.Data (stepWeights)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {D : Datum B} {A : F0 D} {Bz : Z.Base B.p}

instance numberField (A : F0 D) : NumberField ↥(D.K ⊔ A.M) := by
  have := A.finiteDimensional_Mt
  have o : IsOpen (Gal (D.K ⊔ A.M) : Set GQ) := Subgroup.isOpen_mono (H₁ := Gal D.K ⊓ Gal A.Mt)
    (fun g h => mem_sup.2 ⟨h.1, (A.hM g).2 (((A.hMt g).1 h.2).imp_right (·.1))⟩) ((FrobeniusInertiaGalois₂.isOpen_Gal _).inter (FrobeniusInertiaGalois₂.isOpen_Gal _))
  exact { to_finiteDimensional := (InfiniteGalois.isOpen_iff_finite _).1 o }

variable (A)
abbrev grpM : Subgroup GQ := Gal (D.kF ⊔ A.M)
theorem open_M : IsOpen (grpM A : Set GQ) :=
  Subgroup.isOpen_mono (FrobeniusInertiaGalois₂.Gal_anti (sup_le_sup_right (sup_le D.hEK D.hFK) _)) (FrobeniusInertiaGalois₂.isOpen_Gal (D.K ⊔ A.M))

def psi (g : GQ) : Qp B.p := (A.ψ g).val 0 0

theorem psi_char : Z.IsChar (grpM A) .univ (psi A) :=
  ⟨(continuous_id.matrix_elem 0 0).comp_continuousOn A.rep.2,
    by simp [psi, show A.ψ 1 = 1 by simpa using A.rep.1 1 (one_mem _) 1 (one_mem _)],
    fun a x b y => by simp [psi, A.rep.1 a x b y, Matrix.mul_apply], by simp⟩

variable (Bz) in
theorem exists_weights_conj_neg : ∃ k, Z.PadicHeckeCharacter.HasSenWeights Bz (psi A) k ∧ (∀ g, k (Qb.conj * g) = -k g) ∧
    ∀ g, (Finset.univ.val.map fun a => k (g * A.t a)) = ArtinGalois.Data.stepWeights B.b B.κ := by
  have cc : Qb.conj * Qb.conj = 1 := AlgEquiv.ext fun x => Qb.toC.injective (by simp [Qb.toComplex_conj])
  have o := Z.PadicHeckeCharacter.open_loc Bz (open_M A)
  have dt : ∀ g, psi A g = (Matrix.GeneralLinearGroup.det (A.ψ g)).val := fun g => (Matrix.det_fin_one _).symm
  have good : ∀ g, (∀ x ∈ B.E, Bz.emb g x = B.jp x) → P.HasWt (fun s => P.padicLogarithm (psi A (Bz.loc g s))) 1 (A.w (Bz.emb g)) := fun g h => by
    have ch := Z.PadicHeckeCharacter.char_loc Bz (Z.PadicHeckeCharacter.char_congr (psi_char A) fun g _ => dt g) g
    have ht := A.ht (Bz.inducedPlace g).ideal (R.Construct.isOver (Bz.char_inducedPlace g)) _ (Bz.ind_inducedPlace g) h 1
    rw [show DworkFamily.St.localGaloisSubgroup _ _ _ = (grpM A).comap (Bz.locHom g).toMonoidHom from Subgroup.ext fun _ => BoundaryDataConstruction.mem_locR_iff_loc_mem_galois] at ht
    have := ch.hasWt (o g) 1
    rw [P.weight_eq_neg_of_hodgeTateWeight (o g) ch (fun s _ => by rw [Function.comp, ← dt, ← BoundaryDataConstruction.res_eq]; rfl) ht, Int.cast_neg, neg_neg] at this
    simp only [dt]; exact this
  have flip : ∀ g (i : ℤ), P.HasWt (fun s => P.padicLogarithm (psi A (Bz.loc g s))) 1 i → P.HasWt (fun s => P.padicLogarithm (psi A (Bz.loc (Qb.conj * g) s))) 1 ↑(-i) := fun g i h => by
    rw [Int.cast_neg]
    refine h.neg.congr (((o g).eventually_mem (one_mem _)).mono fun s (m : Bz.loc g s ∈ grpM A) => ?_)
    rw [← P.plog_inv (Z.PadicHeckeCharacter.char_norm (open_M A) (psi_char A) m), show Qb.conj * g = g * (g⁻¹ * Qb.conj * g) by group, Bz.loc_mul_left,
      show (g⁻¹ * Qb.conj * g)⁻¹ = g⁻¹ * Qb.conj * g by simp [mul_assoc, inv_eq_of_mul_eq_one_left cc], dt, dt,
      A.anti _ ⟨Qb.toC.comp (g : Qb →+* Qb), fun x => by simp [Qb.toComplex_conj]⟩ _ m, map_inv, Units.val_inv_eq_inv_val]
  have two : ∀ g, (∀ x ∈ B.E, Bz.emb g x = B.jp x) ∨ ∀ x ∈ B.E, Bz.emb (Qb.conj * g) x = B.jp x := fun g => by_contra fun n => by
    have two : Nat.card (B.E →+* Qp B.p) = 2 := by rw [Nat.card_eq_fintype_card, Embeddings.card, ← B.dE]
    have := ((Nat.card_eq_two_iff' (B.jp.comp (algebraMap B.E Qb))).1 two).unique
      (y₁ := (Bz.emb (Qb.conj * g)).comp (algebraMap B.E Qb)) (y₂ := (Bz.emb g).comp (algebraMap B.E Qb))
      (fun k => n (.inr fun x h => RingHom.congr_fun k ⟨x, h⟩)) fun k => n (.inl fun x h => RingHom.congr_fun k ⟨x, h⟩)
    refine IsTotallyComplex.complexEmbedding_not_isReal (Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap B.E Qb)))
      (RingHom.ext fun x => (Qb.toComplex_conj (g x)).symm.trans (congrArg Qb.toC ((Bz.emb 1).injective (?_ : Bz.emb 1 ((Qb.conj * g) x) = Bz.emb 1 (g x)))))
    rw [← Bz.emb_mul, ← Bz.emb_mul, one_mul, one_mul]; exact RingHom.congr_fun this x
  have : ∀ g, ∃ i : ℤ, P.HasWt (fun s => P.padicLogarithm (psi A (Bz.loc g s))) 1 i := fun g => (two g).elim (fun h => ⟨_, good g h⟩) fun h =>
    ⟨_, by simpa only [← mul_assoc, cc, one_mul] using flip _ _ (good _ h)⟩
  choose k hk using this
  have anti : ∀ g, k (Qb.conj * g) = -k g := fun g => Int.cast_injective ((hk _).unique (flip _ _ (hk g)))
  have dist : ∀ g, (∀ x ∈ B.E, Bz.emb g x = B.jp x) → (Finset.univ.val.map fun a => k (g * A.t a)) = ArtinGalois.Data.stepWeights B.b B.κ := fun g h =>
    (Multiset.map_congr rfl fun a _ => (Int.cast_injective ((hk _).unique (good _ fun x hx => by
      rw [Bz.emb_mul, FrobeniusInertiaGalois₂.mem_Gal.1 (A.cos.1 a) x (D.hEK hx), h x hx]))).trans
      (congrArg A.w (RingHom.ext fun x => by exact Bz.emb_mul ..))).trans (A.dist _ h)
  refine ⟨k, hk, anti, fun g => (two g).elim (dist g) fun h => ?_⟩
  rw [← Multiset.map_id (ArtinGalois.Data.stepWeights _ _), ← step_neg, ← dist _ h, Multiset.map_map]
  simp only [Function.comp, mul_assoc, anti, neg_neg, id]

variable {A} (η : A.Wax →* (Qp B.p)ˣ)

def psiEta (g : GQ) : Qp B.p := psi A g * η (A.xi g)

variable {η} {n : ℕ} (hη : ∀ g, η g ^ B.p ^ n = 1)
include hη

theorem eta_loc {g} (hg : g ∈ grpM A) : ∀ᶠ x in 𝓝 g, η (A.xi x) = η (A.xi g) := by
  filter_upwards [(A.isW.cont.continuousAt ((open_M A).mem_nhds hg)).eventually
    (eventually_norm_sub_lt _ (zpow_pos (Nat.cast_pos.2 B.fp.out.pos) (-n : ℤ)))] with x hx
  choose y hy using fun i => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 ((norm_le_pi_norm _ i).trans hx.le))
  rw [← div_eq_one, ← _root_.map_div, ← hη (.ofAdd y), ← map_pow]
  exact congrArg η (Multiplicative.toAdd.injective (funext fun i => (hy i).trans (by simp)))

omit hη in
theorem xi_one : A.xi 1 = 1 := show A.a 1 = 0 by simpa using A.isW.hom 1 (one_mem _) 1 (one_mem _)

theorem psiEta_char : Z.IsChar (grpM A) .univ (psiEta η) := Z.PadicHeckeCharacter.char_mul (ψ := fun g => (η (A.xi g)).val) (psi_char A)
  ⟨fun g hg => (continuousAt_const.congr ((eta_loc hη hg).mono fun _ e => congrArg Units.val e.symm)).continuousWithinAt, by simp [xi_one],
    fun a x b y => by simp [ArtinGalois.Fam.F0.xi, A.isW.hom a x b y], by simp⟩

theorem psiEta_small {g} (hg : g ∈ grpM A) : ‖psiEta η g - 1‖ < 1 := by
  rw [show psiEta η g - 1 = psi A g * (η (A.xi g) - 1) + (psi A g - 1) by rw [psiEta]; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (A.prop g hg))
  rw [norm_mul, Z.PadicHeckeCharacter.char_norm (open_M A) (psi_char A) hg, one_mul]
  exact C.GaussSum.norm_sub_one_lt (p := B.p) (n := n) (by rw [← map_natCast (algebraMap ℚ_[B.p] _), norm_algebraMap']; exact Padic.norm_p_lt_one)
    (congrArg Units.val (hη _))

omit hη in
theorem mem_M_iff {g} (hg : g ∈ Gal D.K) : g ∈ Gal (D.K ⊔ A.M) ↔ g ∈ grpM A :=
  (mem_sup.trans (and_iff_right hg)).trans (mem_sup.trans (and_iff_right (FrobeniusInertiaGalois₂.Gal_anti (sup_le D.hEK D.hFK) hg))).symm

variable (Bz) in
theorem exists_padicAvatar₂ : ∃ α : Z.Form, α.G = Gal (D.K ⊔ A.M) ∧ (α.IsPadicAvatar Bz.ι fun g => (psiEta η g : ℂ_[B.p])) ∧
    (∀ g k, k ∈ weights B g ↔ ∃ h ∈ Gal D.K, k ∈ α.wt (g * h)) ∧ ∀ g, ∀ i ∈ α.wt g, ∀ j ∈ α.wt (Qb.conj * g), i + j = 0 := by
  obtain ⟨k, hk, anti, dist⟩ := exists_weights_conj_neg A Bz
  have w : Z.PadicHeckeCharacter.HasSenWeights Bz (psiEta η) k := fun g => (hk g).congr
    ((((Bz.locHom g).continuous.tendsto' 1 1 (map_one (Bz.locHom g))).eventually (eta_loc hη (one_mem _))).mono fun s (e : η (A.xi (Bz.loc g s)) = _) => by
      simp [psiEta, e, xi_one, psi])
  obtain ⟨χ, a, al, e, av⟩ := w.exists_hecke (K := D.K ⊔ A.M) (Z.PadicHeckeCharacter.char_res (psiEta_char hη) fun g h => (mem_M_iff (mem_sup.1 h).1).1 h)
  have wt : ∀ g, (Z.Form.ofHecke al).wt g = {k g} := fun g => by rw [e]; rfl
  refine ⟨.ofHecke al, rfl, (Z.Form.isHecke_ofHecke al).isPadicAvatar_iff.2 av, fun g i => ?_, by simp [wt, anti]⟩
  simp only [weights, ← dist g, wt, Finset.mem_singleton, Multiset.mem_toFinset, Multiset.mem_map]
  refine ⟨fun ⟨a, _, e⟩ => ⟨_, A.cos.1 a, e.symm⟩, ?_⟩
  rintro ⟨h, m, rfl⟩
  obtain ⟨b, hb⟩ := A.cos.2.2 h m
  refine ⟨b, Finset.mem_univ_val _, ?_⟩
  rw [e]
  exact congrArg a (RingHom.ext fun x => congrArg (fun y => Qb.toC (g y)) ((A.t b).symm_apply_eq.1 (hb x)).symm)

end ArtinSoluble.X.D9.InducedApproximants
