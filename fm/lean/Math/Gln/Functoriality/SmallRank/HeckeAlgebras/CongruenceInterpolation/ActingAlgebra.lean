import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AbstractCongruence
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open scoped Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
namespace TameTaylorWilesSystems.ParahoricCharacters
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem ne_pow (K : ℕ) : NeZero (l ^ K) := ⟨(pow_pos (Fact.out : l.Prime).pos K).ne'⟩

def evA (E : Cf l) (K : ℕ) (ζ : Ql l) (hζ : ζ ^ (l ^ K) = 1) : PolarisedDeformation.DiamondGroupRing E 1 K →ₐ[OE E] Ql l :=
  have := ne_pow (l := l) K
  AddMonoidAlgebra.lift _ _ _
    { toFun := fun m => ζ ^ ((Multiplicative.toAdd m) 0).val
      map_one' := by simp
      map_mul' := fun a b => by
        rw [← pow_add, pow_eq_pow_mod _ hζ,
          pow_eq_pow_mod (((Multiplicative.toAdd a) 0).val + _) hζ]
        simp [ZMod.val_add] }

theorem ev_eq (E : Cf l) (K : ℕ) (ζ : Ql l) (hζ : ζ ^ (l ^ K) = 1) (x : PolarisedDeformation.DiamondGroupRing E 1 K) :
    ev E K ζ x = evA E K ζ hζ x := by
  simp only [evA, AddMonoidAlgebra.lift_apply, ev, Finsupp.sum, Algebra.smul_def]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem gRhom : GroupRingEvalHom := fun l _ E K ζ hζ => by
  refine ⟨by rw [ev_eq E K ζ hζ, map_one], fun x y => ?_⟩
  simp only [ev_eq E K ζ hζ, map_add, map_mul, and_self]

theorem gRsep : GroupRingSeparated := by
  intro l _ E K x h
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have : NeZero (l ^ K) := ⟨(pow_pos hl K).ne'⟩
  let P₀ : (OE E)[X] := x.coeff.sum fun m r => C r * X ^ (m 0).val
  let ι : OE E →+* Ql l := (OE E).subtype
  let P : (Ql l)[X] := P₀.map ι
  have hev : ∀ ζ : Ql l, P.eval ζ = ev E K ζ x := fun ζ => by
    simp [P, P₀, ev, Finsupp.sum, Polynomial.map_sum, eval_finsetSum, ι]
  have hdeg : P.natDegree < l ^ K := by
    refine lt_of_le_of_lt (natDegree_map_le) ?_
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := l ^ K - 1) _ _ fun m _ => ?_) ?_
    · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := ZMod.val_lt (m 0)
      omega
    · have := pow_pos hl K
      omega
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) (l ^ K)
  have hP : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
    (Polynomial.nthRootsFinset (l ^ K) (1 : Ql l))
    (fun z hz => by
      rw [hev]
      exact h z (by simpa [Polynomial.mem_nthRootsFinset (pow_pos hl K)] using hz))
    (by rw [hζ₀.card_nthRootsFinset]; exact hdeg)
  have hP₀ : P₀ = 0 := Polynomial.map_injective ι Subtype.val_injective (by simpa [P] using hP)
  have hc : ∀ m, x.coeff m = P₀.coeff (m 0).val := fun m => by
    simp only [P₀, Finsupp.sum, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hm : m ∈ x.coeff.support
    · rw [Finset.sum_eq_single m (fun b _ hb => ?_) (fun h => (h hm).elim)]
      · simp
      · rw [if_neg, mul_zero]
        intro e
        refine hb (funext fun i => ?_)
        rw [Subsingleton.elim i 0]
        exact (ZMod.val_injective _ e).symm
    · rw [Finsupp.notMem_support_iff.1 hm]
      refine (Finset.sum_eq_zero fun b hb => ?_).symm
      rw [if_neg, mul_zero]
      intro e
      refine hm ?_
      have : m = b := funext fun i => by
        rw [Subsingleton.elim i 0]
        exact ZMod.val_injective _ e
      exact this ▸ hb
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  rw [hc, hP₀]
  simp

theorem norm_root {ζ : Ql l} {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1) : ‖ζ‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 (by rw [← norm_pow, hζ, norm_one])

theorem root_near {K : ℕ} {ζ : Ql l} (hζ : ζ ^ (l ^ K) = 1) (k : ℕ) : ‖ζ ^ k - 1‖ < 1 := by
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have h1 : ‖ζ‖ = 1 := norm_root (pow_pos hl K).ne' hζ
  have hm : ζ ∈ Ol l := UnitarySimilitudeShimura.Cl.mem_Ol.2 h1.le
  let z : Ol l := ⟨ζ, hm⟩
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have h2 : residue (Ol l) z ^ (l ^ K) = 1 := by
    rw [← map_pow, show z ^ (l ^ K) = 1 from Subtype.ext hζ, map_one]
  have h3 : residue (Ol l) z = 1 := by
    have : (residue (Ol l) z - 1) ^ (l ^ K) = 0 := by
      rw [sub_pow_char_pow, h2, one_pow, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos hl K).ne' |>.1 this)
  have h4 : residue (Ol l) (z ^ k - 1) = 0 := by simp [h3]
  simpa [z] using res_iff.1 h4

theorem ev_near (E : Cf l) {K : ℕ} {ζ : Ql l} (hζ : ζ ^ (l ^ K) = 1) (x : PolarisedDeformation.DiamondGroupRing E 1 K) :
    ‖ev E K ζ x - ((PolarisedDeformation.aug E 1 K x : OE E) : Ql l)‖ < 1 := by
  rw [ev_eq E K ζ hζ]
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Subring.coe_add, add_sub_add_comm]
    exact norm_add_lt_of_lt_of_lt₂ hx hy
  | single m r =>
    have e : evA E K ζ hζ (AddMonoidAlgebra.single m r) - ((PolarisedDeformation.aug E 1 K (AddMonoidAlgebra.single m r) : OE E) : Ql l) =
        (r : Ql l) * (ζ ^ (m 0).val - 1) := by
      rw [← ev_eq E K ζ hζ]
      simp [PolarisedDeformation.aug, AddMonoidAlgebra.lift_apply, ev, mul_sub]
    rw [e, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (nle r)).trans_lt (root_near hζ _)

end
end TameTaylorWilesSystems.ParahoricCharacters
end
section

open scoped Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1
namespace TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
noncomputable section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {Pt : Type}

theorem pi_int [Finite Pt] {c : Pt → Ql l} (h : ∀ p, ‖c p‖ ≤ 1) : IsIntegral (OE E) c := by
  have := Fintype.ofFinite Pt
  choose f hm hf using fun p => integral_of_norm (E := E) (h p)
  refine ⟨∏ p, f p, monic_prod_of_monic _ _ fun p _ => hm p, ?_⟩
  rw [← aeval_def]
  funext q
  have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom (OE E) (fun _ : Pt => Ql l) q) c (∏ p, f p)
  refine this.symm.trans ?_
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ q) (by simpa [aeval_def] using hf q)

theorem unit_pi [Finite Pt] (B : Subalgebra (OE E) (Pt → Ql l)) (h : ∀ c ∈ B, ∀ p, ‖c p‖ ≤ 1) (b : B)
    (h1 : ∀ p, ‖(b : Pt → Ql l) p‖ = 1) : IsUnit b := by
  have hle : B ≤ integralClosure (OE E) (Pt → Ql l) := fun c hc => pi_int (h c hc)
  let j := Subalgebra.inclusion hle
  have h0 : ∀ p, (b : Pt → Ql l) p ≠ 0 := fun p e => by simpa [e] using h1 p
  have h2 : (j : B →+* integralClosure (OE E) (Pt → Ql l)).IsIntegral :=
    .tower_top (algebraMap (OE E) B) _ (by
      rw [j.comp_algebraMap]; exact Algebra.IsIntegral.isIntegral)
  have h3 : IsIntegral (OE E) (fun p => ((b : Pt → Ql l) p)⁻¹) := pi_int fun p => by
    rw [norm_inv, h1, inv_one]
  exact (h2.isLocalHom (Subalgebra.inclusion_injective hle)).map_nonunit b
    (.of_mul_eq_one ⟨_, h3⟩ (Subtype.ext (funext fun p => mul_inv_cancel₀ (h0 p))))

theorem res_mem {s : Set (Pt → Ql l)} (hs : ∀ c ∈ s, ∃ o : OE E, ∀ p, ‖c p - o‖ < 1)
    {b : Pt → Ql l} (hb : b ∈ Algebra.adjoin (OE E) s) : ∃ o : OE E, ∀ p, ‖b p - o‖ < 1 := by
  have le1 : ∀ c : Ql l, ∀ o : OE E, ‖c - o‖ < 1 → ‖c‖ ≤ 1 := fun c o ho => by
    simpa using (IsUltrametricDist.norm_add_le_max (c - o) o).trans (max_le ho.le (nle o))
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap o => exact ⟨o, fun p => (congrArg norm (sub_self _)).trans_lt (by simp)⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, fun p => by
      rw [Pi.add_apply, Subring.coe_add, add_sub_add_comm]; exact norm_add_lt_of_lt_of_lt₂ (ha p) (hb p)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a * b, fun p => ?_⟩
    have h0 := le1 _ _ (hb p)
    rw [Pi.mul_apply, Subring.coe_mul, show x p * y p - a * b = (x p - a) * y p + a * (y p - b) by ring]
    exact norm_add_lt_of_lt_of_lt₂
      (by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (ha p) h0)
      (by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (nle a) (norm_nonneg _) (hb p))

theorem exists_completeNoetherianLocal_subring (fd : FiniteDimensional ℚ_[l] E) [Finite Pt] [Nonempty Pt]
    (B : Subalgebra (OE E) (Pt → Ql l)) [Module.Finite (OE E) B]
    (res : ∀ b ∈ B, ∃ o : OE E, ∀ p, ‖b p - o‖ < 1) :
    ∃ (C : CompleteNoetherianLocalAlgebra E) (j : C.R →ₐ[OE E] (Pt → Ql l)), Function.Injective j ∧ j.range = B ∧ (∀ x p, ‖j x p‖ ≤ 1) ∧
      ∀ x p, x ∈ maximalIdeal C.R ↔ ‖j x p‖ < 1 := by
  have le1 : ∀ c : Ql l, ∀ o : OE E, ‖c - o‖ < 1 → ‖c‖ ≤ 1 := fun c o ho => by
    simpa using (IsUltrametricDist.norm_add_le_max (c - o) o).trans (max_le ho.le (nle o))
  have le2 : ∀ c ∈ B, ∀ p, ‖c p‖ ≤ 1 := fun c hc p =>
    let ⟨o, ho⟩ := res c hc; le1 _ o (ho p)
  have hu : ∀ (b : B) (p : Pt), b ∈ nonunits B ↔ ‖(b : Pt → Ql l) p‖ < 1 := fun b p => by
    refine ⟨fun h => by_contra fun h1 => h (unit_pi B le2 b fun q => ?_), fun h hu => ?_⟩
    · obtain ⟨o, ho⟩ := res b b.2
      refine le_antisymm (le2 _ b.2 q) (not_lt.1 fun h2 => h1 ?_)
      have e : (b : Pt → Ql l) p = ((b : Pt → Ql l) p - o) - ((b : Pt → Ql l) q - o) + (b : Pt → Ql l) q := by
        ring
      rw [e, sub_eq_add_neg]
      exact norm_add_lt_of_lt_of_lt₂ (norm_add_lt_of_lt_of_lt₂ (ho p) (by rw [norm_neg]; exact ho q)) h2
    · obtain ⟨c, hc⟩ := hu.exists_right_inv
      have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (le2 _ c.2 p)
      rw [← norm_mul] at this
      have e := congrFun (congrArg Subtype.val hc) p
      simp only [Subalgebra.coe_mul, Pi.mul_apply, OneMemClass.coe_one, Pi.one_apply] at e
      rw [e] at this
      simp at this
  obtain ⟨p₀⟩ := ‹Nonempty Pt›
  have : IsLocalRing B := .of_nonunits_add fun a b ha hb => by
    rw [hu _ p₀] at *
    exact norm_add_lt_of_lt_of_lt₂ ha hb
  have := noethO fd
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing (OE E) B
  have := complO' fd
  let J := (maximalIdeal (OE E)).map (algebraMap (OE E) B)
  have : IsPrecomplete J B := IsPrecomplete.map_algebraMap_iff.2 (prec_fin _)
  have hu' : ∀ (b : B) (p : Pt), b ∈ maximalIdeal B ↔ ‖(b : Pt → Ql l) p‖ < 1 := hu
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal B) (J := J) (by
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun p ⟨h1, hp⟩ => maximalIdeal_le_of_isIntegral_quotient (S := OE E) hp fun o ho =>
      h1 (Ideal.mem_map_of_mem _ ho)) (Ideal.fg_of_isNoetherianRing _)
  have : IsPrecomplete (maximalIdeal B) B := prec_cof k ((Ideal.pow_le_pow_right k.le_succ).trans hk)
    (Ideal.map_le_iff_le_comap.2 fun o ho => (hu' _ p₀).2 (mem_lam.1 ho))
  exact ⟨{ R := B, complete := ⟨⟩, lam := fun o ho => (hu' _ p₀).2 ho, res := fun r =>
    (res _ r.2).imp fun o ho => (hu' _ p₀).2 (ho p₀) }, B.val, Subtype.val_injective, Subalgebra.range_val B, fun x p => le2 _ x.2 p, fun x p => hu' x p⟩

end
end TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
namespace TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
noncomputable section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {K d : ℕ} {Pt : Type}

def Acts (ζ : Pt → Ql l) (P : Pt → Submodule (Ql l) (Fin d → Ql l))
    (Y : Matrix (Fin d) (Fin d) (PolarisedDeformation.DiamondGroupRing E 1 K)) (b : Pt → Ql l) : Prop :=
  ∀ p, ∀ v ∈ P p, Y.map (ev E K (ζ p)) *ᵥ v = b p • v

theorem map_ev {ζ : Pt → Ql l} (hζ : ∀ p, ζ p ^ (l ^ K) = 1) (Y : Matrix (Fin d) (Fin d) (PolarisedDeformation.DiamondGroupRing E 1 K)) (p : Pt) :
    Y.map (ev E K (ζ p)) = (evA E K (ζ p) (hζ p)).toRingHom.mapMatrix Y := by
  ext i j; exact ev_eq E K _ (hζ p) _

def Rel (ζ : Pt → Ql l) (hζ : ∀ p, ζ p ^ (l ^ K) = 1) (P : Pt → Submodule (Ql l) (Fin d → Ql l)) :
    Subalgebra (OE E) (Matrix (Fin d) (Fin d) (PolarisedDeformation.DiamondGroupRing E 1 K) × (Pt → Ql l)) where
  carrier := {y | Acts ζ P y.1 y.2}
  mul_mem' := fun {x y} hx hy p v hv => by
    have h1 := hy p v hv
    have h2 := hx p _ ((P p).smul_mem (y.2 p) hv)
    change (x.1 * y.1).map (ev E K (ζ p)) *ᵥ v = (x.2 p * y.2 p) • v
    rw [map_ev hζ, map_mul, ← Matrix.mulVec_mulVec, ← map_ev hζ, ← map_ev hζ, h1, h2, smul_smul]
  add_mem' := fun {x y} hx hy p v hv => by
    have h1 := hy p v hv
    have h2 := hx p v hv
    change (x.1 + y.1).map (ev E K (ζ p)) *ᵥ v = (x.2 p + y.2 p) • v
    rw [map_ev hζ, map_add, Matrix.add_mulVec, ← map_ev hζ, ← map_ev hζ, h1, h2, add_smul]
  algebraMap_mem' := fun o p v hv => by
    change (algebraMap (OE E) (Matrix (Fin d) (Fin d) (PolarisedDeformation.DiamondGroupRing E 1 K)) o).map (ev E K (ζ p)) *ᵥ v =
      (algebraMap (OE E) (Pt → Ql l) o) p • v
    have e : (algebraMap (OE E) (Matrix (Fin d) (Fin d) (PolarisedDeformation.DiamondGroupRing E 1 K)) o).map (ev E K (ζ p)) =
        (o : Ql l) • (1 : Matrix (Fin d) (Fin d) (Ql l)) := by
      rw [map_ev hζ]
      ext i j
      by_cases h : i = j
      · simp only [h, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply, if_true,
          Matrix.smul_apply, Matrix.one_apply_eq]
        exact ((evA E K (ζ p) (hζ p)).commutes o).trans (by simp; rfl)
      · simp [h, Matrix.algebraMap_matrix_apply]
    rw [e, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

theorem val_bound {c : ℕ} (hc : c ≤ K) (ζ : Pt → Ql l)
    (P : Pt → Submodule (Ql l) (Fin d → Ql l))
    (hsp : ∀ z : Ql l, z ^ (l ^ K) = 1 → ⨆ (p : Pt) (_ : ζ p = z), P p = ⊤) (hne : ∀ p, P p ≠ ⊥)
    (Y : Matrix (Fin d) (Fin d) (PolarisedDeformation.DiamondGroupRing E 1 K)) (b : Pt → Ql l) (hY : Acts ζ P Y b) (p₀ : Pt)
    (hp₀ : ζ p₀ = 1) (hb : ∀ p, ζ p ^ (l ^ c) ≠ 1 → b p = 0) :
    ‖b p₀‖ ≤ ‖(l : Ql l) ^ (K - c)‖ := by
  have h0 : ∀ z : Ql l, z ^ (l ^ K) = 1 → z ^ (l ^ c) ≠ 1 → Y.map (ev E K z) = 0 := fun z h1 h2 => by
    have : ⨆ (p : Pt) (_ : ζ p = z), P p ≤ LinearMap.ker (Y.map (ev E K z)).mulVecLin :=
      iSup₂_le fun p hp v hv => by
        have := hY p v hv
        rw [hb p (hp ▸ h2), zero_smul, hp] at this
        simpa using this
    rw [hsp z h1] at this
    refine Matrix.mulVec_injective (funext fun v => ?_)
    simpa using this (Submodule.mem_top (x := v))
  have h1 : ∀ u w, ∃ y : OE E, PolarisedDeformation.aug E 1 K (Y u w) = (l : OE E) ^ (K - c) * y := fun u w =>
    gRint l E K c (Y u w) hc fun z h1 h2 => by
      simpa using congrFun (congrFun (h0 z h1 h2) u) w
  choose W hW using h1
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (hne p₀)
  have hd : Nonempty (Fin d) := by
    by_contra h
    exact hv0 (funext fun i => (h ⟨i⟩).elim)
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have hu' : ∀ w, ‖v w‖ ≤ ‖v u‖ := fun w => hu w (Finset.mem_univ _)
  have hvu : 0 < ‖v u‖ := by
    by_contra h
    have : ∀ w, v w = 0 := fun w => norm_le_zero_iff.1 ((hu' w).trans (not_lt.1 h))
    exact hv0 (funext this)
  have h2 := congrFun (hY p₀ v hv) u
  have h3 : ∀ x, ev E K 1 x = ((PolarisedDeformation.aug E 1 K x : OE E) : Ql l) := fun x => by
    simp [PolarisedDeformation.aug, AddMonoidAlgebra.lift_apply, ev, Finsupp.sum]
  simp only [hp₀, Matrix.mulVec, dotProduct, Matrix.map_apply, h3, hW, Pi.smul_apply, smul_eq_mul,
    Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast] at h2
  have h4 : ‖∑ w, ((W u w : OE E) : Ql l) * v w‖ ≤ ‖v u‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun w _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (nle _)).trans (hu' w)
  simp only [mul_assoc] at h2
  rw [← Finset.mul_sum] at h2
  have h5 := congrArg norm h2
  rw [norm_mul, norm_mul] at h5
  have h6 : ‖b p₀‖ * ‖v u‖ ≤ ‖(l : Ql l) ^ (K - c)‖ * ‖v u‖ := by
    rw [← h5]
    exact mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
  exact le_of_mul_le_mul_right h6 hvu

theorem acts_alg {ζ : Pt → Ql l} (hζ : ∀ p, ζ p ^ (l ^ K) = 1) (P : Pt → Submodule (Ql l) (Fin d → Ql l))
    (x : PolarisedDeformation.DiamondGroupRing E 1 K) :
    Acts ζ P (algebraMap _ (Matrix (Fin d) (Fin d) (PolarisedDeformation.DiamondGroupRing E 1 K)) x) fun p => ev E K (ζ p) x := fun p v _ => by
  have e : (algebraMap _ (Matrix (Fin d) (Fin d) (PolarisedDeformation.DiamondGroupRing E 1 K)) x).map (ev E K (ζ p)) =
      ev E K (ζ p) x • (1 : Matrix (Fin d) (Fin d) (Ql l)) := by
    ext i j
    by_cases h : i = j
    · simp [h, Matrix.algebraMap_matrix_apply]
    · have := (gRhom l E K (ζ p) (hζ p)).2 0 0
      simp [h, Matrix.algebraMap_matrix_apply]
      simpa using this.1
  rw [e, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem exB (fd : FiniteDimensional ℚ_[l] E) {ζ : Pt → Ql l} (hζ : ∀ p, ζ p ^ (l ^ K) = 1)
    (P : Pt → Submodule (Ql l) (Fin d → Ql l)) (hne : ∀ p, P p ≠ ⊥) (H : Set G)
    (t : G → Matrix (Fin d) (Fin d) (PolarisedDeformation.DiamondGroupRing E 1 K)) (T : G → Pt → Ql l)
    (hact : ∀ g ∈ H, Acts ζ P (t g) (T g)) (hres : ∀ g ∈ H, ∃ o : OE E, ∀ p, ‖T g p - o‖ < 1) :
    ∃ B : Subalgebra (OE E) (Pt → Ql l), Module.Finite (OE E) B ∧
      (∀ x : PolarisedDeformation.DiamondGroupRing E 1 K, (fun p => ev E K (ζ p) x) ∈ B) ∧ (∀ g ∈ H, T g ∈ B) ∧
      (∀ b ∈ B, ∃ Y : Matrix (Fin d) (Fin d) (PolarisedDeformation.DiamondGroupRing E 1 K), Acts ζ P Y b) ∧
      ∀ b ∈ B, ∃ o : OE E, ∀ p, ‖b p - o‖ < 1 := by
  let Mx := Matrix (Fin d) (Fin d) (PolarisedDeformation.DiamondGroupRing E 1 K)
  let s' : Set (Mx × (Pt → Ql l)) :=
    (Set.range fun x : PolarisedDeformation.DiamondGroupRing E 1 K => (algebraMap _ Mx x, fun p => ev E K (ζ p) x)) ∪
      ((fun g => (t g, T g)) '' H)
  let L := Algebra.adjoin (OE E) s'
  have hLR : L ≤ Rel ζ hζ P := Algebra.adjoin_le (by
    rintro _ (⟨x, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact acts_alg hζ P x
    · exact hact g hg)
  let sn := AlgHom.snd (OE E) Mx (Pt → Ql l)
  have := noethO fd
  have hLf : Module.Finite (OE E) L := by
    let f : L →ₗ[OE E] Mx := (LinearMap.fst (OE E) Mx (Pt → Ql l)) ∘ₗ L.val.toLinearMap
    refine Module.Finite.of_injective f fun x y e => Subtype.ext (Prod.ext e (funext fun p => ?_))
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (hne p)
    have h1 := hLR x.2 p v hv
    have h2 := hLR y.2 p v hv
    have e' : x.1.1 = y.1.1 := e
    rw [e', h2] at h1
    exact smul_left_injective _ hv0 h1.symm
  refine ⟨L.map sn, ?_, fun x => ?_, fun g hg => ?_, ?_, ?_⟩
  · have h := (Module.Finite.iff_fg (N := Subalgebra.toSubmodule L)).1 hLf
    exact (Module.Finite.iff_fg (N := Subalgebra.toSubmodule (L.map sn))).2 (by
      rw [Subalgebra.map_toSubmodule]; exact h.map sn.toLinearMap)
  · exact ⟨_, Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩), rfl⟩
  · exact ⟨_, Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩), rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.1, hLR hy⟩
  · intro b hb
    rw [show L.map sn = Algebra.adjoin (OE E) (sn '' s') from AlgHom.map_adjoin _ _] at hb
    refine res_mem ?_ hb
    rintro _ ⟨_, ⟨x, rfl⟩ | ⟨g, hg, rfl⟩, rfl⟩
    · exact ⟨PolarisedDeformation.aug E 1 K x, fun p => ev_near E (hζ p) x⟩
    · exact hres g hg

end
end TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
end
