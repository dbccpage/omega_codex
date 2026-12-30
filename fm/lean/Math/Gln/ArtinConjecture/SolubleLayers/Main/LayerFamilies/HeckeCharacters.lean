import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.InitialFormBaseChange
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Weights
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.InitialFormSlopes
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicCharacterWeight
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaussSum
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension}
open Topology

instance (G : Ground Δ c) : NumberField ↥(G.D.K ⊔ G.A.M) := by
  have := G.A.finiteDimensional_Mt
  have o : IsOpen (Gal (G.D.K ⊔ G.A.M) : Set GQ) := Subgroup.isOpen_mono (H₁ := Gal G.D.K ⊓ Gal G.A.Mt)
    (fun g h => mem_sup.2 ⟨h.1, (G.A.hM g).2 (((G.A.hMt g).1 h.2).imp_right (·.1))⟩) ((FrobeniusInertiaGalois₂.isOpen_Gal _).inter (FrobeniusInertiaGalois₂.isOpen_Gal _))
  exact { to_finiteDimensional := (InfiniteGalois.isOpen_iff_finite _).1 o }

variable (G)
abbrev grpM : Subgroup GQ := Gal (G.D.kF ⊔ G.A.M)
theorem open_M : IsOpen (grpM G : Set GQ) :=
  Subgroup.isOpen_mono (FrobeniusInertiaGalois₂.Gal_anti (sup_le_sup_right (sup_le G.D.hEK G.D.hFK) _)) (FrobeniusInertiaGalois₂.isOpen_Gal (G.D.K ⊔ G.A.M))

def psi (g : GQ) : Qp B.p := (G.A.ψ g).val 0 0

theorem psi_char : Z.IsChar (grpM G) .univ (psi G) :=
  ⟨(continuous_id.matrix_elem 0 0).comp_continuousOn G.A.rep.2,
    by simp [psi, show G.A.ψ 1 = 1 by simpa using G.A.rep.1 1 (one_mem _) 1 (one_mem _)],
    fun a x b y => by simp [psi, G.A.rep.1 a x b y, Matrix.mul_apply], by simp⟩

variable (Bz) in
theorem exists_weights_axis_character : ∃ k, Z.PadicHeckeCharacter.HasSenWeights Bz (psi G) k ∧ (∀ g, k (Qb.conj * g) = -k g) ∧
    ∀ g, (Finset.univ.val.map fun a => k (g * G.A.t a)) = ArtinGalois.Data.stepWeights B.b B.κ := by
  have cc : Qb.conj * Qb.conj = 1 := AlgEquiv.ext fun x => Qb.toC.injective (by simp [Qb.toComplex_conj])
  have o := Z.PadicHeckeCharacter.open_loc Bz (open_M G)
  have dt : ∀ g, psi G g = (Matrix.GeneralLinearGroup.det (G.A.ψ g)).val := fun g => (Matrix.det_fin_one _).symm
  have good : ∀ g, (∀ x ∈ B.E, Bz.emb g x = B.jp x) → P.HasWt (fun s => P.padicLogarithm (psi G (Bz.loc g s))) 1 (G.A.w (Bz.emb g)) := fun g h => by
    have ch := Z.PadicHeckeCharacter.char_loc Bz (Z.PadicHeckeCharacter.char_congr (psi_char G) fun g _ => dt g) g
    have ht := G.A.ht (Bz.inducedPlace g).ideal (R.Construct.isOver (Bz.char_inducedPlace g)) _ (Bz.ind_inducedPlace g) h 1
    rw [show DworkFamily.St.localGaloisSubgroup _ _ _ = (grpM G).comap (Bz.locHom g).toMonoidHom from Subgroup.ext fun _ => BoundaryDataConstruction.mem_locR_iff_loc_mem_galois] at ht
    have := ch.hasWt (o g) 1
    rw [P.weight_eq_neg_of_hodgeTateWeight (o g) ch (fun s _ => by rw [Function.comp, ← dt, ← BoundaryDataConstruction.res_eq]; rfl) ht, Int.cast_neg, neg_neg] at this
    simp only [dt]; exact this
  have flip : ∀ g (i : ℤ), P.HasWt (fun s => P.padicLogarithm (psi G (Bz.loc g s))) 1 i → P.HasWt (fun s => P.padicLogarithm (psi G (Bz.loc (Qb.conj * g) s))) 1 ↑(-i) := fun g i h => by
    rw [Int.cast_neg]
    refine h.neg.congr (((o g).eventually_mem (one_mem _)).mono fun s (m : Bz.loc g s ∈ grpM G) => ?_)
    rw [← P.plog_inv (Z.PadicHeckeCharacter.char_norm (open_M G) (psi_char G) m), show Qb.conj * g = g * (g⁻¹ * Qb.conj * g) by group, Bz.loc_mul_left,
      show (g⁻¹ * Qb.conj * g)⁻¹ = g⁻¹ * Qb.conj * g by simp [mul_assoc, inv_eq_of_mul_eq_one_left cc], dt, dt,
      G.A.anti _ ⟨Qb.toC.comp (g : Qb →+* Qb), fun x => by simp [Qb.toComplex_conj]⟩ _ m, map_inv, Units.val_inv_eq_inv_val]
  have two : ∀ g, (∀ x ∈ B.E, Bz.emb g x = B.jp x) ∨ ∀ x ∈ B.E, Bz.emb (Qb.conj * g) x = B.jp x := fun g => by_contra fun n => by
    have two : Nat.card (B.E →+* Qp B.p) = 2 := by rw [Nat.card_eq_fintype_card, Embeddings.card, ← B.dE]
    have := ((Nat.card_eq_two_iff' (B.jp.comp (algebraMap B.E Qb))).1 two).unique
      (y₁ := (Bz.emb (Qb.conj * g)).comp (algebraMap B.E Qb)) (y₂ := (Bz.emb g).comp (algebraMap B.E Qb))
      (fun k => n (.inr fun x h => RingHom.congr_fun k ⟨x, h⟩)) fun k => n (.inl fun x h => RingHom.congr_fun k ⟨x, h⟩)
    refine IsTotallyComplex.complexEmbedding_not_isReal (Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap B.E Qb)))
      (RingHom.ext fun x => (Qb.toComplex_conj (g x)).symm.trans (congrArg Qb.toC ((Bz.emb 1).injective (?_ : Bz.emb 1 ((Qb.conj * g) x) = Bz.emb 1 (g x)))))
    rw [← Bz.emb_mul, ← Bz.emb_mul, one_mul, one_mul]; exact RingHom.congr_fun this x
  have : ∀ g, ∃ i : ℤ, P.HasWt (fun s => P.padicLogarithm (psi G (Bz.loc g s))) 1 i := fun g => (two g).elim (fun h => ⟨_, good g h⟩) fun h =>
    ⟨_, by simpa only [← mul_assoc, cc, one_mul] using flip _ _ (good _ h)⟩
  choose k hk using this
  have anti : ∀ g, k (Qb.conj * g) = -k g := fun g => Int.cast_injective ((hk _).unique (flip _ _ (hk g)))
  have dist : ∀ g, (∀ x ∈ B.E, Bz.emb g x = B.jp x) → (Finset.univ.val.map fun a => k (g * G.A.t a)) = ArtinGalois.Data.stepWeights B.b B.κ := fun g h =>
    (Multiset.map_congr rfl fun a _ => (Int.cast_injective ((hk _).unique (good _ fun x hx => by
      rw [Bz.emb_mul, FrobeniusInertiaGalois₂.mem_Gal.1 (G.A.cos.1 a) x (G.D.hEK hx), h x hx]))).trans
      (congrArg G.A.w (RingHom.ext fun x => by exact Bz.emb_mul ..))).trans (G.A.dist _ h)
  refine ⟨k, hk, anti, fun g => (two g).elim (dist g) fun h => ?_⟩
  rw [← Multiset.map_id (ArtinGalois.Data.stepWeights _ _), ← step_neg, ← dist _ h, Multiset.map_map]
  simp only [Function.comp, mul_assoc, anti, neg_neg, id]

variable {G} (η : G.A.Wax →* (Qp B.p)ˣ)

def psiEta (g : GQ) : Qp B.p := psi G g * η (G.A.xi g)

variable {η} {n : ℕ} (hη : ∀ g, η g ^ B.p ^ n = 1)
include hη

theorem eta_loc {g} (hg : g ∈ grpM G) : ∀ᶠ x in 𝓝 g, η (G.A.xi x) = η (G.A.xi g) := by
  filter_upwards [(G.A.isW.cont.continuousAt ((open_M G).mem_nhds hg)).eventually
    (eventually_norm_sub_lt _ (zpow_pos (Nat.cast_pos.2 B.fp.out.pos) (-n : ℤ)))] with x hx
  choose y hy using fun i => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 ((norm_le_pi_norm _ i).trans hx.le))
  rw [← div_eq_one, ← _root_.map_div, ← hη (.ofAdd y), ← map_pow]
  exact congrArg η (Multiplicative.toAdd.injective (funext fun i => (hy i).trans (by simp)))

omit hη in
theorem xi_one : G.A.xi 1 = 1 := show G.A.a 1 = 0 by simpa using G.A.isW.hom 1 (one_mem _) 1 (one_mem _)

theorem psiEta_char : Z.IsChar (grpM G) .univ (psiEta η) := Z.PadicHeckeCharacter.char_mul (ψ := fun g => (η (G.A.xi g)).val) (psi_char G)
  ⟨fun g hg => (continuousAt_const.congr ((eta_loc hη hg).mono fun _ e => congrArg Units.val e.symm)).continuousWithinAt, by simp [xi_one],
    fun a x b y => by simp [ArtinGalois.Fam.F0.xi, G.A.isW.hom a x b y], by simp⟩

theorem psiEta_small {g} (hg : g ∈ grpM G) : ‖psiEta η g - 1‖ < 1 := by
  rw [show psiEta η g - 1 = psi G g * (η (G.A.xi g) - 1) + (psi G g - 1) by rw [psiEta]; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (G.A.prop g hg))
  rw [norm_mul, Z.PadicHeckeCharacter.char_norm (open_M G) (psi_char G) hg, one_mul]
  exact C.GaussSum.norm_sub_one_lt (p := B.p) (n := n) (by rw [← map_natCast (algebraMap ℚ_[B.p] _), norm_algebraMap']; exact Padic.norm_p_lt_one)
    (congrArg Units.val (hη _))

omit hη in
theorem mem_M_iff (le : G.D.K ≤ G'.D.K) {g} (hg : g ∈ Gal G'.D.K) : g ∈ Gal (G'.D.K ⊔ G'.A.M) ↔ g ∈ grpM G :=
  (mem_M G' hg le_rfl).trans (mem_galois_sup_iff G (FrobeniusInertiaGalois₂.Gal_anti le hg)).symm

variable (Bz) in
theorem exists_avatar_with_weights (le : G.D.K ≤ G'.D.K) : ∃ α : Z.Form, α.G = Gal (G'.D.K ⊔ G'.A.M) ∧ (α.IsPadicAvatar Bz.ι fun g => (psiEta η g : ℂ_[B.p])) ∧
    (∀ g k, k ∈ weights B g ↔ ∃ h ∈ Gal G'.D.K, k ∈ α.wt (g * h)) ∧ ∀ g, ∀ i ∈ α.wt g, ∀ j ∈ α.wt (Qb.conj * g), i + j = 0 := by
  obtain ⟨k, hk, anti, dist⟩ := exists_weights_axis_character G' Bz
  have w : Z.PadicHeckeCharacter.HasSenWeights Bz (psiEta η) k := fun g => (hk g).congr
    ((((Bz.locHom g).continuous.tendsto' 1 1 (map_one (Bz.locHom g))).eventually (eta_loc hη (one_mem _))).mono fun s (e : η (G.A.xi (Bz.loc g s)) = _) => by
      simp [psiEta, e, xi_one, psi, G.initialFamilyOf.1, G'.initialFamilyOf.1])
  obtain ⟨χ, a, al, e, av⟩ := w.exists_hecke (K := G'.D.K ⊔ G'.A.M) (Z.PadicHeckeCharacter.char_res (psiEta_char hη) fun g h => (mem_M_iff le (mem_sup.1 h).1).1 h)
  have wt : ∀ g, (Z.Form.ofHecke al).wt g = {k g} := fun g => by rw [e]; rfl
  refine ⟨.ofHecke al, rfl, (Z.Form.isHecke_ofHecke al).isPadicAvatar_iff.2 av, fun g i => ?_, by simp [wt, anti]⟩
  simp only [weights, ← dist g, wt, Finset.mem_singleton, Multiset.mem_toFinset, Multiset.mem_map]
  refine ⟨fun ⟨a, _, e⟩ => ⟨_, G'.A.cos.1 a, e.symm⟩, ?_⟩
  rintro ⟨h, m, rfl⟩
  obtain ⟨b, hb⟩ := G'.A.cos.2.2 h m
  refine ⟨b, Finset.mem_univ_val _, ?_⟩
  rw [e]
  exact congrArg a (RingHom.ext fun x => congrArg (fun y => Qb.toC (g y)) ((G'.A.t b).symm_apply_eq.1 (hb x)).symm)

end ArtinSoluble.Main.LayerFamilies
