import Gln.Functoriality.SmallRank.LFunctions.SatoTate.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquarePoles
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate.HeckeCharacterSatake₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k : Fld} [NumberField k]
theorem localComponentClass_heckeCharacter (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.localComponentClass χ.cusp v = ch (lch χ v) := by
  have i : AutomorphicRepresentationsGL.IsIsomorphicRep (χ.cusp.loc v) (LocalCoefficients.chr (ptV k v) (lch χ v)) :=
    AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalCoefficients.locF_holds _ _ _ v).2.2.1 _ (χ.isLoc v))
  exact LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i
theorem ord_eq_one_of_norm_eq_inv {v : AutomorphicTensorProduct.Pl k} (x : (ptV k v).Kˣ) (hx : ‖x.val‖ = (SymplecticTransfer.qv v)⁻¹) :
    WeilDeligneTheory.E.F.od x = 1 := by
  have n1 : ‖x.val‖ = SymplecticTransfer.qv (ptV k v).v ^ (-WeilDeligneTheory.E.F.od x) := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ x)
  have n2 : SymplecticTransfer.qv v ^ (-WeilDeligneTheory.E.F.od x) = SymplecticTransfer.qv v ^ (-1 : ℤ) := by
    rw [zpow_neg_one, ← hx]; exact n1.symm
  have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne' n2
  omega
theorem nu_val {v : AutomorphicTensorProduct.Pl k} (z : ℂ) (x : (ptV k v).Kˣ) (hx : ‖x.val‖ = (SymplecticTransfer.qv v)⁻¹) :
    (nu (ptV k v) z x : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-z) := by
  rw [PolarisedDeformation.kb.normPowerChar_apply_eq_cpow, ord_eq_one_of_norm_eq_inv _ hx]
  show ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ _ = _
  simp
theorem sat_char (v0 : AutomorphicTensorProduct.Pl k) (χ : Hecke k) : ∀ᶠ v in cofinite, ∀ x : (AdelicSymplecticBasics.Fv k v)ˣ,
    ‖(x : AdelicSymplecticBasics.Fv k v)‖ = (SymplecticTransfer.qv v)⁻¹ → AutomorphicTensorProduct.sat (χ.cusp.loc v) = {(χ.χ (localIdeleEmbedding₂ v x) : ℂ)} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds k 1 χ.cusp v0 one_pos
  filter_upwards [hs] with v hv x hx
  obtain ⟨-, -, -, -, -, -, -, -, -, hz, -, -, -⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds k 1 χ.cusp v one_pos
  obtain ⟨-, Z, h1, h2⟩ := hz hv
  rw [localComponentClass_heckeCharacter, (cuspidal_charClass (χ.loc_cont v)).supp] at h2
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 (by simpa using (congrArg Multiset.card h2).symm)
  have e : lch χ v = nu _ z := charClass_injective (by simpa using h2)
  have e2 : (χ.χ (localIdeleEmbedding₂ v x) : ℂ) = (nu (ptV k v) z x : ℂ) := by
    rw [← e]; exact congrArg Units.val (Hecke.loc_apply _ _ _).symm
  rw [h1, e2, nu_val z x hx]
  simp
end ArtinSatoTate.HeckeCharacterSatake₂
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate.HeckeCharacterSatake₂
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
abbrev Q := MaassForm.RatAsTotallyRealField.K
section nrm
variable {K : Type} [Field K] [NumberField K] (v : AdelicSymplecticBasics.Pl K)
theorem nat_le (n : ℕ) : ‖(n : Fv K v)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact SymplecticTransfer.norm_add_le_of_le_local ih (by simp)
theorem int_le (n : ℤ) : ‖(n : Fv K v)‖ ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using nat_le v m
  · simpa using nat_le v m
theorem coprime_nrm {p n : ℕ} (hp : ‖(p : Fv K v)‖ < 1) (h : Nat.Coprime p n) : ‖(n : Fv K v)‖ = 1 := by
  obtain ⟨a, b, e⟩ := Int.isCoprime_iff_gcd_eq_one.2 (show Int.gcd (p : ℤ) n = 1 by simpa using h)
  have e' : (a : Fv K v) * p + b * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Fv K v) e
  refine le_antisymm (nat_le v n) (by_contra fun hlt => ?_)
  have hlt := not_le.1 hlt
  have h1 : ‖(a : Fv K v) * p‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (int_le v a)).trans_lt hp
  have h2 : ‖(b : Fv K v) * n‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (int_le v b)).trans_lt hlt
  have := (IsUltrametricDist.norm_add_le_max ((a : Fv K v) * p) (b * n)).trans_lt (max_lt h1 h2)
  rw [e'] at this; simp at this
end nrm
theorem idK_sub {U : Set (FiniteAdeles₄ Q)} (hU : U ∈ 𝓝 (0 : FiniteAdeles₄ Q)) : ∃ p, (LocalHarmonicAnalysis.FlathNumberField.idK (K := Q) p : Set (FiniteAdeles₄ Q)) ⊆ U :=
  CompatibilityTheory.exists_subset_nhds_of_isCompact (V := fun p => (LocalHarmonicAnalysis.FlathNumberField.idK (K := Q) p : Set (FiniteAdeles₄ Q)))
    (directed_of_isDirected_le fun p q (h : p ≤ q) x hx => ⟨hx.1, fun v hv => (hx.2 v (h.1 hv)).trans
      (Nat.one_div_le_one_div h.2)⟩)
    (fun p => isCompact_integralFiniteAdeles₄.of_isClosed_subset ((LocalHarmonicAnalysis.FlathNumberField.idK p).isClosed_of_isOpen (LocalHarmonicAnalysis.FlathNumberField.isOpen_idK p)) fun _ h => h.1) (U := U)
    fun x hx => by
      obtain rfl : x = 0 := ext_ev fun v => by
        rw [map_zero, ← norm_le_zero_iff]
        exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
          (Set.mem_iInter.1 hx ({v}, k)).2 v (Finset.mem_singleton_self v)
      exact hU
theorem norm_unitary_hecke_archIdele_one {K : Type} [Field K] [NumberField K] (μ : Hecke K) (u : μ.cusp.Unitary) : ‖(μ.χ (aI 1) : ℂ)‖ = 1 := by
  obtain ⟨s, hs0, hs⟩ := u
  obtain ⟨φ, hφ, g, h0⟩ := μ.cusp.exists_ne
  have e := mul_right_cancel₀ h0 ((hs φ hφ 1 g).symm.trans (μ.isChar.isCentralCharacter_of_isChar φ hφ _ g))
  rw [← e]; simp [Complex.norm_exp, hs0]
variable (e : AutomorphicTensorProduct.Pl Q ≃ Nat.Primes)
  (he : ∀ v, ArtinSatoTate.PlaceNorm₂ v = e v ∧ SymplecticTransfer.qv v = (e v : ℕ) ∧ ‖((e v : ℕ) : AdelicSymplecticBasics.Fv Q v)‖ = ((e v : ℕ) : ℝ)⁻¹)
include he
theorem p_lt (v : AutomorphicTensorProduct.Pl Q) : ‖((e v : ℕ) : Fv Q v)‖ < 1 := by
  rw [(he v).2.2]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (e v).2.one_lt)
theorem nat_nrm (v : AutomorphicTensorProduct.Pl Q) {n : ℕ} (h : ¬ (e v : ℕ) ∣ n) : ‖(n : Fv Q v)‖ = 1 :=
  coprime_nrm v (p_lt e he v) (((e v).2.coprime_iff_not_dvd).2 h)
theorem sq_one (μ : Hecke Q) (u : μ.cusp.Unitary) (h : ∀ᶠ v in cofinite, ∀ a ∈ AutomorphicTensorProduct.sat (μ.cusp.loc v), a ^ 2 = 1) (x) :
    μ.χ x ^ 2 = 1 := by
  have v0 : AutomorphicTensorProduct.Pl Q := e.symm ⟨2, Nat.prime_two⟩
  have ne : ∀ v : AutomorphicTensorProduct.Pl Q, ((e v : ℕ) : Fv Q v) ≠ 0 := fun v => Nat.cast_ne_zero.2 (e v).2.ne_zero
  have hs : ∀ᶠ v in cofinite, AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf (μ.pow 2).cusp one_pos} : AutomorphicTensorProduct.Isob Q) v =
      AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf (Hecke.one Q).cusp one_pos} : AutomorphicTensorProduct.Isob Q) v := by
    filter_upwards [sat_char v0 μ, sat_char v0 (μ.pow 2), h] with v h1 h2 h3
    have hn : ‖(Units.mk0 _ (ne v) : (Fv Q v)ˣ).val‖ = (SymplecticTransfer.qv v)⁻¹ := by
      rw [Units.val_mk0, (he v).2.2, (he v).2.1]
    have a := h3 _ (by rw [h1 _ hn]; exact Multiset.mem_singleton_self _)
    simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
    have b : (((μ.pow 2).χ (localIdeleEmbedding₂ v (Units.mk0 _ (ne v))) : ℂˣ) : ℂ) = 1 := by simpa [Hecke.pow] using a
    rw [h2 _ hn, (AutomorphicTensorProduct.one_sat AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds v).2, b]
  have U1 : (μ.pow 2).cusp.Unitary := Hecke.unitary_of _ (by have := norm_unitary_hecke_archIdele_one μ u; simp [Hecke.pow, this])
  have := AutomorphicTensorProduct.TensorProductFromCohomology.SP_unitaryIsobaricStrongMultiplicityOne Q _ _ (fun π hπ => by
    rw [Multiset.mem_singleton] at hπ; subst hπ; exact U1) (fun π hπ => by
    rw [Multiset.mem_singleton] at hπ; subst hπ; exact AutomorphicTensorProduct.one_unit) hs
  have c1 := congrArg Subtype.val (Multiset.singleton_inj.1 this)
  have e1 : (μ.pow 2).cusp = (Hecke.one Q).cusp := eq_of_heq (Sigma.mk.inj c1).2
  have o := congrArg Hecke.χ (Hecke.cusp_inj e1)
  simpa [Hecke.pow, Hecke.one] using congrArg (· x) o
end ArtinSatoTate.HeckeCharacterSatake₂
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate.HeckeCharacterSatake₂
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
theorem ev_inv {K : Type} [Field K] [NumberField K] (x : (FiniteAdeles₄ K)ˣ) (w) : ev w (x⁻¹).val = (ev w x.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul]; simp)
def tt (S : Finset (AutomorphicTensorProduct.Pl Q)) (a : Qˣ) : (FiniteAdeles₄ Q)ˣ := ∏ v ∈ S, (localIdeleEmbedding₂ v (Units.map (algebraMap Q (Fv Q v)).toMonoidHom a)).2
theorem ev_tt (S : Finset (AutomorphicTensorProduct.Pl Q)) (a : Qˣ) (w) :
    ev w (tt S a).val = if w ∈ S then algebraMap Q (Fv Q w) a else 1 := by
  induction S using Finset.induction_on with
  | empty => simp [tt]
  | insert v S hv ih =>
    rw [tt, Finset.prod_insert hv, Units.val_mul, map_mul, ← tt, ih]
    by_cases h : w = v
    · subst h; simp [hv, localIdeleEmbedding₂, ev_update_self]
    · simp [h, localIdeleEmbedding₂, ev_update_ne h]
theorem tt_mul (S : Finset (AutomorphicTensorProduct.Pl Q)) (a b : Qˣ) : tt S (a * b) = tt S a * tt S b :=
  Units.ext (ext_ev fun w => by
    rw [Units.val_mul, map_mul, ev_tt, ev_tt, ev_tt]
    split_ifs <;> simp)
def uq (a : ℕ) (h : a ≠ 0) : Qˣ := Units.mk0 (a : Q) (Nat.cast_ne_zero.2 h)
theorem natUnit_mul {a b : ℕ} (ha hb h) : uq (a * b) h = uq a ha * uq b hb := Units.ext (by simp [uq])
@[simp] theorem algebraMap_natUnit (a h w) : algebraMap Q (Fv Q w) (uq a h) = (a : Fv Q w) := by simp [uq]
end ArtinSatoTate.HeckeCharacterSatake₂
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate.HeckeCharacterSatake₂
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
variable (e : AutomorphicTensorProduct.Pl Q ≃ Nat.Primes)
  (he : ∀ v, ArtinSatoTate.PlaceNorm₂ v = e v ∧ SymplecticTransfer.qv v = (e v : ℕ) ∧ ‖((e v : ℕ) : AdelicSymplecticBasics.Fv Q v)‖ = ((e v : ℕ) : ℝ)⁻¹)
include he
omit he in
theorem x_eq {μ : Hecke Q} {a b : (FiniteAdeles₄ Q)ˣ} (h : μ.χ (1, a * b⁻¹) = 1) : μ.χ (1, a) = μ.χ (1, b) := by
  have : ((1, a * b⁻¹) : IdeleGroup₃ Q) = (1, a) * (1, b)⁻¹ := by simp
  rw [this, map_mul, map_inv, mul_inv_eq_one] at h
  exact h
omit he in
theorem ndvd {S : Finset (AutomorphicTensorProduct.Pl Q)} {M a : ℕ} (hS : ∀ v, v ∈ S ↔ (e v : ℕ) ∣ M) (ha : a.Coprime M) {w} (hw : w ∈ S) :
    ¬ (e w : ℕ) ∣ a := fun d =>
  (e w).2.one_lt.ne' (Nat.dvd_one.1 (ha ▸ Nat.dvd_gcd d ((hS w).1 hw)))
theorem wd {S : Finset (AutomorphicTensorProduct.Pl Q)} {M : ℕ} (hS : ∀ v, v ∈ S ↔ (e v : ℕ) ∣ M) {μ : Hecke Q}
    (hl : ∀ x ∈ IntegralFiniteAdeleUnits Q, (∀ v, ‖ev v x.val - 1‖ ≤ ‖(M : Fv Q v)‖) → μ.χ (1, x) = 1) {a b : ℕ} (a0 b0)
    (ha : a.Coprime M) (hb : b.Coprime M) (hab : a ≡ b [MOD M]) : μ.χ (1, tt S (uq a a0)) = μ.χ (1, tt S (uq b b0)) := by
  refine x_eq (hl _ (mem_integralFiniteAdeleUnits_iff.2 fun w => ?_) fun w => ?_)
  all_goals
    rw [Units.val_mul, map_mul, ev_inv, ev_tt, ev_tt]
    by_cases h : w ∈ S
  · simp only [if_pos h, algebraMap_natUnit, norm_mul, norm_inv, nat_nrm e he w (ndvd e hS ha h), nat_nrm e he w (ndvd e hS hb h)]
    simp
  · simp [h]
  · simp only [if_pos h, algebraMap_natUnit]
    obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd.1 hab)
    have hc' : (b : Fv Q w) - a = M * c := by exact_mod_cast congrArg (Int.cast : ℤ → Fv Q w) hc
    have nb : ‖(b : Fv Q w)‖ = 1 := nat_nrm e he w (ndvd e hS hb h)
    have b' : (b : Fv Q w) ≠ 0 := fun z => by simp [z] at nb
    rw [show (a : Fv Q w) * (b : Fv Q w)⁻¹ - 1 = -((M * c) * (b : Fv Q w)⁻¹) by rw [← hc']; field_simp; ring]
    rw [norm_neg, norm_mul, norm_mul, norm_inv, nb, inv_one, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (int_le w c)
  · simp [h]
end ArtinSatoTate.HeckeCharacterSatake₂
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate.HeckeCharacterSatake₂
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
theorem units_nhds {R : Type} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] {U : Set Rˣ} (hU : U ∈ 𝓝 1) :
    ∃ T ∈ 𝓝 (0 : R), ∀ x : Rˣ, x.val - 1 ∈ T → (x⁻¹).val - 1 ∈ T → x ∈ U := by
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨t, ht, htU⟩ := hU
  have ht' : t ∈ 𝓝 ((1 : R), MulOpposite.op (1 : R)) := by simpa using ht
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 ht'
  have hW' : MulOpposite.op ⁻¹' W ∈ 𝓝 (1 : R) := MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hW
  refine ⟨(fun a : R => 1 + a) ⁻¹' (V ∩ MulOpposite.op ⁻¹' W),
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using inter_mem hV hW'), fun x h1 h2 => htU ?_⟩
  have a1 : 1 + (x.val - 1) ∈ V ∩ MulOpposite.op ⁻¹' W := h1
  have a2 : 1 + ((x⁻¹).val - 1) ∈ V ∩ MulOpposite.op ⁻¹' W := h2
  rw [add_sub_cancel] at a1 a2
  exact hVW ⟨a1.1, a2.2⟩
variable (e : AutomorphicTensorProduct.Pl Q ≃ Nat.Primes)
  (he : ∀ v, ArtinSatoTate.PlaceNorm₂ v = e v ∧ SymplecticTransfer.qv v = (e v : ℕ) ∧ ‖((e v : ℕ) : AdelicSymplecticBasics.Fv Q v)‖ = ((e v : ℕ) : ℝ)⁻¹)
include he
theorem nrm_bd (S : Finset (AutomorphicTensorProduct.Pl Q)) (n : ℕ) {v} (hv : v ∈ S) :
    ‖((∏ v ∈ S, (e v : ℕ) ^ (n + 1) : ℕ) : Fv Q v)‖ ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨c, hc⟩ : (e v : ℕ) ^ (n + 1) ∣ ∏ v ∈ S, (e v : ℕ) ^ (n + 1) :=
    Finset.dvd_prod_of_mem (fun v => (e v : ℕ) ^ (n + 1)) hv
  rw [hc]; push_cast
  rw [norm_mul, norm_pow, (he v).2.2, inv_pow]
  refine (mul_le_of_le_one_right (by positivity) (nat_le v c)).trans ?_
  rw [← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have := Nat.lt_pow_self (n := n + 1) (e v).2.one_lt
  exact_mod_cast this.le
omit he in
theorem mem_S (S : Finset (AutomorphicTensorProduct.Pl Q)) (n : ℕ) (v) : v ∈ S ↔ (e v : ℕ) ∣ ∏ v ∈ S, (e v : ℕ) ^ (n + 1) := by
  refine ⟨fun hv => (dvd_pow_self _ (Nat.succ_ne_zero _)).trans
    (Finset.dvd_prod_of_mem (fun v => (e v : ℕ) ^ (n + 1)) hv), fun h => ?_⟩
  obtain ⟨w, hw, d⟩ := (Nat.Prime.prime (e v).2).exists_mem_finset_dvd h
  have d' := (e v).2.dvd_of_dvd_pow d
  have : v = w := e.injective (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (e v).2 (e w).2).1 d'))
  exact this ▸ hw
omit he in
theorem inv_nrm (x : (FiniteAdeles₄ Q)ˣ) (hx : x ∈ IntegralFiniteAdeleUnits Q) (v) : ‖ev v ((x⁻¹).val - 1)‖ = ‖ev v x.val - 1‖ := by
  have h1 : ev v (x⁻¹).val * ev v x.val = 1 := by rw [← map_mul]; simp
  rw [map_sub, map_one, show ev v (x⁻¹).val - 1 = -(ev v (x⁻¹).val * (ev v x.val - 1)) by rw [mul_sub, h1]; ring,
    norm_neg, norm_mul, mem_integralFiniteAdeleUnits_iff.1 (inv_mem hx), one_mul]
theorem level {U : Set (FiniteAdeles₄ Q)ˣ} (hU : U ∈ 𝓝 1) : ∃ (S : Finset (AutomorphicTensorProduct.Pl Q)) (M : ℕ), M ≠ 0 ∧
    (∀ v, v ∈ S ↔ (e v : ℕ) ∣ M) ∧ ∀ x ∈ IntegralFiniteAdeleUnits Q, (∀ v, ‖ev v x.val - 1‖ ≤ ‖(M : Fv Q v)‖) → x ∈ U := by
  obtain ⟨T, hT, hx⟩ := units_nhds hU
  obtain ⟨p, hp⟩ := idK_sub hT
  have key : ∀ a : FiniteAdeles₄ Q, (∀ v, ‖ev v a‖ ≤ ‖((∏ v ∈ p.1, (e v : ℕ) ^ (p.2 + 1) : ℕ) : Fv Q v)‖) → a ∈ T := fun a h =>
    hp ⟨fun v => (h v).trans (nat_le v _), fun v hv => (h v).trans (nrm_bd e he p.1 p.2 hv)⟩
  refine ⟨p.1, _, Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (e v).2.ne_zero, mem_S e p.1 p.2, fun x hu hc => hx x
    (key _ fun v => ?_) (key _ fun v => ?_)⟩
  · rw [map_sub, map_one]; exact hc v
  · rw [inv_nrm x hu]; exact hc v
end ArtinSatoTate.HeckeCharacterSatake₂
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate.HeckeCharacterSatake₂
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
def sq2 (a : ℕ) (h : a ≠ 0) : (RP Q → ℝˣ) × (CP Q → ℂˣ) :=
  (fun _ => Units.mk0 (√(a : ℝ)) (by simpa [Real.sqrt_eq_zero'] using h),
   fun _ => Units.mk0 ((√(a : ℝ) : ℝ) : ℂ) (by simpa [Real.sqrt_eq_zero'] using h))
theorem sq2_sq (a h) : sq2 a h ^ 2 = (principalIdele₂ Q (uq a h)).1 := by
  refine Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)
  · simp [sq2, principalIdele₂, uq]
  · simp only [sq2, principalIdele₂, uq]
    simp [← Complex.ofReal_pow]
theorem ev_j (v w : AutomorphicTensorProduct.Pl Q) (x : (Fv Q v)ˣ) (h : w ≠ v) : ev w (localIdeleEmbedding₂ v x).2.val = 1 := by
  simp [localIdeleEmbedding₂, ev_update_ne h]
theorem ev_j' (v : AutomorphicTensorProduct.Pl Q) (x : (Fv Q v)ˣ) : ev v (localIdeleEmbedding₂ v x).2.val = x := by
  simp [localIdeleEmbedding₂, ev_update_self]
theorem ev_rat (a : Qˣ) (w) : ev w (principalIdele₂ Q a).2.val = algebraMap Q (Fv Q w) a := rfl
abbrev pv (v : AutomorphicTensorProduct.Pl Q) (g : Qˣ) : (Fv Q v)ˣ := Units.map (algebraMap Q (Fv Q v)).toMonoidHom g
variable (e : AutomorphicTensorProduct.Pl Q ≃ Nat.Primes)
  (he : ∀ v, ArtinSatoTate.PlaceNorm₂ v = e v ∧ SymplecticTransfer.qv v = (e v : ℕ) ∧ ‖((e v : ℕ) : AdelicSymplecticBasics.Fv Q v)‖ = ((e v : ℕ) : ℝ)⁻¹)
def xx (S : Finset (AutomorphicTensorProduct.Pl Q)) (v : AutomorphicTensorProduct.Pl Q) (g : Qˣ) : (FiniteAdeles₄ Q)ˣ := (principalIdele₂ Q g).2 * (tt S g)⁻¹ * (localIdeleEmbedding₂ v (pv v g)).2⁻¹
theorem eval_idele_away_from_places {S : Finset (AutomorphicTensorProduct.Pl Q)} {v : AutomorphicTensorProduct.Pl Q} (hv : v ∉ S) {a h} (w) :
    ev w (xx S v (uq a h)).val = if w = v ∨ w ∈ S then 1 else (a : Fv Q w) := by
  have a0 : (a : Fv Q w) ≠ 0 := Nat.cast_ne_zero.2 h
  rw [xx, Units.val_mul, Units.val_mul, map_mul, map_mul, ev_inv, ev_inv, ev_rat, ev_tt, algebraMap_natUnit]
  by_cases hw : w = v
  · subst hw
    rw [ev_j', if_neg hv, if_pos (Or.inl rfl)]
    show (a : Fv Q w) * 1⁻¹ * (algebraMap Q (Fv Q w) (uq a h))⁻¹ = 1
    rw [algebraMap_natUnit]; field_simp
  · rw [ev_j v w _ hw]
    by_cases hS : w ∈ S
    · simp only [hw, hS, or_true, if_true]; field_simp
    · simp [hS, hw]
include he
theorem kp {S : Finset (AutomorphicTensorProduct.Pl Q)} {M : ℕ} (hS : ∀ v, v ∈ S ↔ (e v : ℕ) ∣ M) {μ : Hecke Q}
    (hsq : ∀ x, μ.χ x ^ 2 = 1)
    (hl : ∀ x ∈ IntegralFiniteAdeleUnits Q, (∀ v, ‖ev v x.val - 1‖ ≤ ‖(M : Fv Q v)‖) → μ.χ (1, x) = 1) {v} (hv : v ∉ S) (h) :
    μ.χ (1, tt S (uq (e v) h)) * μ.χ (localIdeleEmbedding₂ v (pv v (uq (e v) h))) = 1 := by
  have hu : xx S v (uq (e v) h) ∈ IntegralFiniteAdeleUnits Q := mem_integralFiniteAdeleUnits_iff.2 fun w => by
    rw [eval_idele_away_from_places hv]
    split_ifs with c
    · simp
    · refine nat_nrm e he w fun d => c (Or.inl ?_)
      exact e.injective (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (e w).2 (e v).2).1 d))
  have hc : ∀ w, ‖ev w (xx S v (uq (e v) h)).val - 1‖ ≤ ‖(M : Fv Q w)‖ := fun w => by
    rw [eval_idele_away_from_places hv]
    split_ifs with c
    · simp
    · rw [nat_nrm e he w fun d => c (Or.inr ((hS w).2 d)), sub_eq_add_neg]
      exact SymplecticTransfer.norm_add_le_of_le_local (nat_le w _) (by simp)
  have d : principalIdele₂ Q (uq (e v) h) = (sq2 (e v) h, 1) ^ 2 * (1, tt S (uq (e v) h)) * localIdeleEmbedding₂ v (pv v (uq (e v) h)) *
      (1, xx S v (uq (e v) h)) := by
    refine Prod.ext ?_ ?_
    · show _ = sq2 (e v) h ^ 2 * 1 * 1 * 1
      rw [mul_one, mul_one, mul_one, sq2_sq]
    · show _ = 1 ^ 2 * tt S (uq (e v) h) * (localIdeleEmbedding₂ v (pv v (uq (e v) h))).2 * xx S v (uq (e v) h)
      rw [xx, one_pow, one_mul]
      generalize tt S (uq (e v) h) = t
      generalize (localIdeleEmbedding₂ v (pv v (uq (e v) h))).2 = j
      calc (principalIdele₂ Q (uq (e v) h)).2 = (principalIdele₂ Q (uq (e v) h)).2 * (t * t⁻¹) * (j * j⁻¹) := by simp
        _ = _ := by ac_rfl
  have := μ.triv (uq (e v) h)
  rw [d, map_mul, map_mul, map_mul, map_pow, hsq, hl _ hu hc, one_mul, mul_one] at this
  exact this
end ArtinSatoTate.HeckeCharacterSatake₂
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
namespace HeckeCharacterSatake₂
theorem sq1 {z : ℂˣ} (h : z ^ 2 = 1) (h' : ‖(z : ℂ) - 1‖ < 1) : z = 1 := by
  have h2 : (z : ℂ) * z = 1 := by
    have := congrArg Units.val h
    rwa [Units.val_pow_eq_pow_val, Units.val_one, pow_two] at this
  rcases mul_self_eq_one_iff.1 h2 with c | c
  · exact Units.ext c
  · rw [c] at h'; norm_num at h'
theorem exists_psi (e : AutomorphicTensorProduct.Pl Q ≃ Nat.Primes)
    (he : ∀ v, ArtinSatoTate.PlaceNorm₂ v = e v ∧ SymplecticTransfer.qv v = (e v : ℕ) ∧ ‖((e v : ℕ) : AdelicSymplecticBasics.Fv Q v)‖ = ((e v : ℕ) : ℝ)⁻¹)
    {S : Finset (AutomorphicTensorProduct.Pl Q)} {M : ℕ} (hM : M ≠ 0) (hS : ∀ v, v ∈ S ↔ (e v : ℕ) ∣ M) {μ : Hecke Q}
    (hl : ∀ x ∈ IntegralFiniteAdeleUnits Q, (∀ v, ‖ev v x.val - 1‖ ≤ ‖(M : Fv Q v)‖) → μ.χ (1, x) = 1) :
    ∃ ψ : DirichletCharacter ℂ M, ∀ (p : ℕ) (p0 : p ≠ 0), p.Coprime M → ψ p = μ.χ (1, tt S (uq p p0)) := by
  have : NeZero M := ⟨hM⟩
  let r : (ZMod M)ˣ → ℕ := fun c => (c : ZMod M).val + M
  have r0 : ∀ c, r c ≠ 0 := fun c => by simp [r, hM]
  have hr : ∀ c, (r c).Coprime M := fun c => by simpa [r] using ZMod.val_coe_unit_coprime c
  have hrc : ∀ c, ((r c : ℕ) : ZMod M) = c := fun c => by simp [r]
  let f : (ZMod M)ˣ →* ℂˣ := MonoidHom.mk' (fun c => μ.χ (1, tt S (uq (r c) (r0 c)))) fun c d => by
    have h := wd e he hS hl (r0 (c * d)) (mul_ne_zero (r0 c) (r0 d)) (hr _) (Nat.Coprime.mul_left (hr c) (hr d))
      ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; rw [hrc, hrc, hrc]; rfl))
    rw [h, natUnit_mul (r0 c) (r0 d), tt_mul, ← map_mul]
    congr 1
    exact Prod.ext (by simp) rfl
  refine ⟨MulChar.ofUnitHom f, fun p p0 hp => ?_⟩
  rw [show (p : ZMod M) = (ZMod.unitOfCoprime p hp : (ZMod M)ˣ) from (ZMod.coe_unitOfCoprime p hp).symm, MulChar.ofUnitHom_coe]
  exact congrArg Units.val (wd e he hS hl (r0 _) p0 (hr _) hp
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [hrc]; simp)))
end HeckeCharacterSatake₂
open HeckeCharacterSatake₂
theorem dir (h : PlQ) : Dir := by
  obtain ⟨e, he⟩ := h
  rintro ⟨⟨n, π⟩, hn, hu⟩ h1 hs
  obtain rfl : n = 1 := h1
  obtain ⟨μ, hμ⟩ := (LocalCoefficients.gl1.2 _ π).exists
  obtain rfl : π = μ.cusp := Subtype.ext hμ
  have hsq := sq_one e he μ hu hs
  have hU : {x : (FiniteAdeles₄ Q)ˣ | ‖(μ.χ (1, x) : ℂ) - 1‖ < 1} ∈ 𝓝 1 := by
    have c : Continuous fun x : (FiniteAdeles₄ Q)ˣ => ‖(μ.χ (1, x) : ℂ) - 1‖ :=
      ((Units.continuous_val.comp (μ.cont.comp (by fun_prop))).sub continuous_const).norm
    refine (isOpen_lt c continuous_const).mem_nhds ?_
    simp [show ((1, 1) : IdeleGroup₃ Q) = 1 from rfl]
  obtain ⟨S, M, hM, hS, hl⟩ := level e he hU
  have hl' : ∀ x ∈ IntegralFiniteAdeleUnits Q, (∀ v, ‖ev v x.val - 1‖ ≤ ‖(M : Fv Q v)‖) → μ.χ (1, x) = 1 :=
    fun x a b => sq1 (hsq _) (hl x a b)
  obtain ⟨ψ, hψ⟩ := exists_psi e he hM hS hl'
  refine ⟨M, ψ, hM, ?_⟩
  filter_upwards [sat_char (e.symm ⟨2, Nat.prime_two⟩) μ, S.finite_toSet.eventually_cofinite_notMem] with v h1 h2
  have p0 : (e v : ℕ) ≠ 0 := (e v).2.ne_zero
  have cop : (e v : ℕ).Coprime M := (e v).2.coprime_iff_not_dvd.2 fun d => h2 ((hS v).2 d)
  have hn : ‖(pv v (uq (e v) p0)).val‖ = (SymplecticTransfer.qv v)⁻¹ := by
    show ‖algebraMap Q (Fv Q v) (uq (e v) p0)‖ = _
    rw [algebraMap_natUnit, (he v).2.2, (he v).2.1]
  have k := kp e he hS hsq hl' h2 p0
  have e1 : μ.χ (localIdeleEmbedding₂ v (pv v (uq (e v) p0))) = μ.χ (1, tt S (uq (e v) p0)) := by
    have := hsq (1, tt S (uq (e v) p0))
    rw [pow_two] at this
    exact mul_left_cancel (k.trans this.symm)
  show AutomorphicTensorProduct.sat (μ.cusp.loc v) = {ψ ((ArtinSatoTate.PlaceNorm₂ v : ℕ) : ZMod M)}
  rw [(he v).1, hψ _ p0 cop, h1 _ hn, e1]
end ArtinSatoTate
end
end
