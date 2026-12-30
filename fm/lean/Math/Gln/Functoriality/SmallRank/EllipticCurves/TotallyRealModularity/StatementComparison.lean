import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteAndInfinitePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
section
open scoped Classical
open NumberField Filter Complex Polynomial IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp Hecke)
noncomputable section
namespace TotallyRealModularity.ModularityStatementComparison
variable {F : Type} [Field F] [NumberField F]

def sg (v : Pl F) : v.adicCompletion F →ₙ+* FiniteAdeleRing (𝓞 F) F where
  toFun x := RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v x
  map_zero' := RestrictedProduct.single_zero ..
  map_add' x y := RestrictedProduct.single_add ..
  map_mul' x y := by
    refine Eq.trans ?_ (RestrictedProduct.single_mul ..); rw [RestrictedProduct.single_eq_same]

def kk (v : Pl F) : GL (Fin 2) (v.adicCompletion F) →* GL (Fin 2) (FiniteAdeleRing (𝓞 F) F) := GT.emb (sg v)

theorem jFin_eq (v : Pl F) (k : GL (Fin 2) (v.adicCompletion F)) : GT.jFin v k = TotallyRealEllipticStatement.jAf (kk v k) := by
  refine Units.ext ?_
  show (1 : Matrix (Fin 2) (Fin 2) (GT.Ad F)) + (k.val - 1).map _ =
    1 + (((1 : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) + (k.val - 1).map (sg v)) - 1).map _
  rw [add_sub_cancel_left]
  rfl

theorem continuous_kk (v : Pl F) : Continuous (kk v) :=
  Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map
    (RamanujanSelberg.FiniteInfinitePlaceEmbedding.single_cont v)))

def st (ψ : GT.G F → ℂ) : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) where
  carrier := {k | ∀ g, ψ (g * TotallyRealEllipticStatement.jAf k) = ψ g}
  one_mem' := fun g => by simp
  mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
  inv_mem' := fun {a} ha g => by
    have := ha (g * TotallyRealEllipticStatement.jAf a⁻¹)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    exact this.symm

variable {φ ψ : GT.G F → ℂ}

theorem keep_fix (h : Keep φ ψ) {k : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)} (hk : ∀ g, φ (g * TotallyRealEllipticStatement.jAf k) = φ g) (g : GT.G F) :
    ψ (g * TotallyRealEllipticStatement.jAf k) = ψ g := by
  have := h (Fin 2) ![1, -1] ![k, 1] (fun g => by simp [Fin.sum_univ_two, hk]) g
  simpa [Fin.sum_univ_two, add_neg_eq_zero] using this

theorem keep_open (h : Keep φ ψ) (ho : IsOpen {k | ∀ g, φ (g * TotallyRealEllipticStatement.jAf k) = φ g}) :
    IsOpen {k | ∀ g, ψ (g * TotallyRealEllipticStatement.jAf k) = ψ g} :=
  Subgroup.isOpen_mono (H₁ := st φ) (H₂ := st ψ) (fun _ hk => keep_fix h hk) ho

theorem keep_unr (h : Keep φ ψ) {v : Pl F} (hu : TotallyRealEllipticStatement.UnramifiedAt φ v) : TotallyRealEllipticStatement.UnramifiedAt ψ v := fun k g => by
  rw [jFin_eq]
  exact keep_fix h (fun g => by rw [← jFin_eq]; exact hu k g) g

theorem keep_hecke (h : Keep φ ψ) {v : Pl F} {c : ℂ} (he : TotallyRealEllipticStatement.HeckeEigen φ v c) : TotallyRealEllipticStatement.HeckeEigen ψ v c := by
  intro ϖ hϖ g
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let X : 𝓞 F ⧸ v.asIdeal → GL (Fin 2) (v.adicCompletion F) := fun b =>
    GT.n (algebraMap (𝓞 F) _ b.out) * GT.diag ϖ 1
  have e : ∀ (f : GT.G F → ℂ) g, GT.heckeT v ϖ f g =
      ∑ b, f (g * TotallyRealEllipticStatement.jAf (kk v (X b))) + f (g * TotallyRealEllipticStatement.jAf (kk v (GT.diag 1 ϖ))) := fun f g => by
    simp only [GT.heckeT, GT.heckeU, finsum_eq_sum_of_fintype, ← jFin_eq, X]
  have := h (Option (Option (𝓞 F ⧸ v.asIdeal))) (fun i => i.elim (-c) fun _ => 1)
    (fun i => i.elim 1 fun j => j.elim (kk v (GT.diag 1 ϖ)) fun b => kk v (X b)) (fun g => by
      have := he ϖ hϖ g
      rw [e] at this
      simp only [Fintype.sum_option, Option.elim, map_one, mul_one, one_mul]
      linear_combination this) g
  simp only [Fintype.sum_option, Option.elim, map_one, mul_one, one_mul] at this
  rw [e]
  linear_combination this

theorem vieta (t : ℂ) : ∃ r r' : ℂ, (X ^ 2 - C t * X + 1 : ℂ[X]).roots = {r, r'} ∧ r + r' = t ∧ r * r' = 1 := by
  set f : ℂ[X] := X ^ 2 - C t * X + 1 with hf
  have hd : f.natDegree = 2 := by rw [hf]; compute_degree!
  have hm : f.Monic := by rw [hf]; monicity!
  have hsp : f.Splits := IsAlgClosed.splits f
  have hcard : Multiset.card f.roots = 2 := by rw [← hsp.natDegree_eq_card_roots, hd]
  obtain ⟨r, r', e⟩ := Multiset.card_eq_two.1 hcard
  have hp : f = (X - C r) * (X - C r') := by
    have := hsp.eq_prod_roots_of_monic hm
    rw [e] at this
    simpa using this
  have hp' : (X ^ 2 - C t * X + 1 : ℂ[X]) = X ^ 2 - C (r + r') * X + C (r * r') := by
    rw [← hf, hp]; simp only [C_add, C_mul]; ring
  refine ⟨r, r', e, ?_, ?_⟩
  · have := congrArg (fun p : ℂ[X] => p.coeff 1) hp'
    simp [coeff_one, coeff_C] at this
    linear_combination this
  · have := congrArg (fun p : ℂ[X] => p.coeff 0) hp
    simpa [hf] using this.symm

theorem prod_frobeniusRoots_eq_one (W : WeierstrassCurve F) (v : Pl F) : (sE W v).prod = 1 := by
  obtain ⟨r, r', e, -, h⟩ := vieta ((a W v : ℂ) / (√(q v) : ℝ))
  rw [sE, e]; simpa using h

theorem sum_sE_eq_a_div_sqrt (W : WeierstrassCurve F) (v : Pl F) : (sE W v).sum = (a W v : ℂ) / (√(q v) : ℝ) := by
  obtain ⟨r, r', e, h, -⟩ := vieta ((a W v : ℂ) / (√(q v) : ℝ))
  rw [sE, e]; simpa using h

theorem q_pos (v : Pl F) : 0 < q v := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := inferInstance
  exact Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem exists_unif (v : Pl F) : ∃ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) := by
  obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer F
  have h : Valued.v (p : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hp]
  refine ⟨Units.mk0 _ fun h0 => ?_, h⟩
  rw [h0, map_zero] at h
  exact WithZero.zero_ne_coe h
theorem modE : ModEOf := by
  intro hG hM hC hU hT F _ _ _ W _ ⟨π, hW, hp⟩
  have hcc := hC F 2 π two_pos hW.1 ((hM F W).2.mono fun v hv => by rw [(hp v hv).2, prod_frobeniusRoots_eq_one])
  obtain ⟨φ, h0, hl, hs⟩ := hU F π hW hcc
  obtain ⟨ψ, h1, hk, hw⟩ := hT F φ h0
  have hlev := keep_open hk hl
  have hvk : ∀ v, IsOpen {k | ∀ g, ψ (g * GT.jFin v k) = ψ g} := fun v => by
    simp only [jFin_eq]
    exact hlev.preimage (continuous_kk v)
  have hgood : ∀ v, Good W v → TotallyRealEllipticStatement.UnramifiedAt ψ v ∧ TotallyRealEllipticStatement.HeckeEigen ψ v (a W v) := fun v hv => by
    obtain ⟨h2, h3⟩ := hs v (hp v hv).1
    refine ⟨keep_unr hk h2, keep_hecke hk ?_⟩
    have e : (((√(q v) : ℝ)) : ℂ) * (RamanujanSelberg.satR π v).sum = a W v := by
      have hq : (((√(q v) : ℝ)) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < √(q v) := Real.sqrt_pos.2 (by exact_mod_cast q_pos v)
        exact_mod_cast this.ne'
      rw [(hp v hv).2, sum_sE_eq_a_div_sqrt]; field_simp
    rwa [e] at h3
  refine ⟨⟨ψ, h1.1, h1.2.1, hw, hvk, fun v hv => hgood v hv⟩,
    fun hH => ⟨ψ, ⟨h1.1, h1.2.1, hlev, fun w hw' => hH F ψ h1 w hw' (hw w hw')⟩, fun v hv => hgood v hv⟩, fun v hv => ?_⟩
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  obtain ⟨h2, h3⟩ := hgood v hv
  have := (hG F (Or.inl ‹_›)).1 ψ v ϖ (a W v) h1.1 hϖ h2 (h3 ϖ hϖ)
  rw [Complex.norm_intCast] at this
  exact this
end TotallyRealModularity.ModularityStatementComparison
end
end
section
open scoped Classical
open NumberField Filter Complex
open AutomorphicRepresentationsGL (Cusp Hecke HeckeM ms)
noncomputable section
namespace TotallyRealModularity.ModularityStatementComparison
variable {F : Type} [Field F] [NumberField F]

theorem hecke_one_loc_eq_one (v : Pl F) : (Hecke.one F).loc v = 1 := by
  have := Classical.epsilon_spec (p := fun c : (AdelicSymplecticBasics.Fv F v)ˣ →* ℂˣ => ∀ x, c x = (Hecke.one F).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x)) ⟨1, fun x => rfl⟩
  ext x; rw [Hecke.loc, this x]; rfl

theorem heckeM_trivialCharacter_loc (v : Pl F) : HeckeM ((Hecke.one F).cusp.loc v) fun _ => 1 := by
  have h1 := LocalCoefficients.BaseChangeRankOne.one_loc (Hecke.one F) v
  rw [hecke_one_loc_eq_one] at h1
  exact (h1.hecke continuous_const _).2 (by simp [LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar])

theorem one_unit : (Hecke.one F).cusp.Unitary := Hecke.unitary_of _ (by simp [Hecke.one])

theorem sqrt_cpow (Q : ℕ) : (((√Q : ℝ)) : ℂ) = (Q : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  simp

theorem sum_multiset_fin_two (α : Fin 2 → ℂ) : (ms α).sum = α 0 + α 1 := by
  simp [ms]

theorem prod_multiset_fin_two (α : Fin 2 → ℂ) : (ms α).prod = α 0 * α 1 := by
  simp [ms]

theorem eul_eq {Q : ℕ} (hQ : 0 < Q) (t : ℂ) (α : Fin 2 → ℂ) (h1 : α 0 + α 1 = t / (√Q : ℝ)) (h2 : α 0 * α 1 = 1) (s : ℂ) :
    RankinSelbergTheory.eul α (fun _ : Fin 1 => 1) ((Q : ℂ) ^ (-(s - 1 / 2))) = 1 - t * (Q : ℂ) ^ (-s) + (Q : ℂ) ^ (1 - 2 * s) := by
  have q0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have r0 : (((√Q : ℝ)) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √Q := Real.sqrt_pos.2 (by exact_mod_cast hQ)
    exact_mod_cast this.ne'
  have ex : (Q : ℂ) ^ (-(s - 1 / 2)) = ((√Q : ℝ) : ℂ) * (Q : ℂ) ^ (-s) := by
    rw [sqrt_cpow, ← Complex.cpow_add _ _ q0]; congr 1; ring
  have ex2 : (Q : ℂ) ^ (1 - 2 * s) = (Q : ℂ) ^ (-(s - 1 / 2)) * (Q : ℂ) ^ (-(s - 1 / 2)) := by
    rw [← Complex.cpow_add _ _ q0]; congr 1; ring
  have ht : t = (α 0 + α 1) * ((√Q : ℝ) : ℂ) := by rw [h1]; field_simp
  simp only [RankinSelbergTheory.eul, Fin.prod_univ_two, Finset.univ_unique, Finset.prod_singleton, mul_one]
  rw [ex2, ht, ex]
  linear_combination (((√Q : ℝ) : ℂ) * (Q : ℂ) ^ (-s)) ^ 2 * h2

theorem hw : EntireOfModular := by
  intro hP F _ _ W ⟨π, hW, hp⟩ S hS
  have ex : ∀ v : Pl F, ∃ α : Fin 2 → ℂ, v ∉ S → HeckeM (π.loc v) α ∧ ms α = sE W v := fun v => by
    by_cases h : v ∈ S
    · exact ⟨0, fun h' => absurd h h'⟩
    obtain ⟨hs, he⟩ := hp v (hS v h)
    obtain ⟨α, hα⟩ := (RamanujanSelberg.satakeLocalComponentProperties_holds F 2 π v).2.2.1.1 hs
    exact ⟨α, fun _ => ⟨hα, by rw [← he, (RamanujanSelberg.satakeLocalComponentProperties_holds F 2 π v).2.2.2 α hα]⟩⟩
  choose α hα using ex
  have s1 : RankinSelbergTheory.Sat π S α := fun v hv => (hα v hv).1
  have s2 : RankinSelbergTheory.Sat (Hecke.one F).cusp S (fun _ _ => 1) := fun v _ => heckeM_trivialCharacter_loc v
  obtain ⟨L, dL, -, hL, -⟩ := (hP F 2 1 π (Hecke.one F).cusp S α _ two_pos one_pos hW.1 one_unit s1 s2).1
    (fun t ⟨h, _⟩ => absurd h (by norm_num))
  refine ⟨fun s => L (s - 1 / 2), dL.comp (differentiable_id.sub_const _), fun s hs => ?_⟩
  have := hL (s - 1 / 2) (by simp; linarith)
  have e : ∀ v : {v // v ∉ S}, (1 - a W v.1 * (q v.1 : ℂ) ^ (-s) + (q v.1 : ℂ) ^ (1 - 2 * s))⁻¹ =
      (RankinSelbergTheory.eul (α v.1) (fun _ => 1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s - 1 / 2))))⁻¹ := fun v => by
    have hm := (hα v.1 v.2).2
    have hq : (SymplecticTransfer.qv v.1 : ℂ) = (q v.1 : ℂ) := by simp [SymplecticTransfer.qv, q]
    rw [hq, eul_eq (q_pos v.1) (a W v.1) (α v.1) (by rw [← sum_multiset_fin_two, hm, sum_sE_eq_a_div_sqrt]) (by rw [← prod_multiset_fin_two, hm, prod_frobeniusRoots_eq_one])]
  rw [show (fun v : {v // v ∉ S} => (1 - a W v.1 * (q v.1 : ℂ) ^ (-s) + (q v.1 : ℂ) ^ (1 - 2 * s))⁻¹) = _ from funext e]
  exact this

theorem textbookModularityOfMain_holds₂ : TextbookModularityOfMain := by
  intro hM hA F _ _ _ E _
  obtain ⟨-, ⟨hE, -⟩, hS⟩ := hM F E
  refine ⟨hA F E, fun S hSg => ?_, fun hc => ?_⟩
  · obtain ⟨L, hL, h⟩ := hE S fun v hv => by_contra fun hg => hv (hSg v hg)
    exact ⟨L, hL, h⟩
  · intro α β h1 h2 h3
    have h := hS hc α β h1 h2 h3
    have e : (∫ x in α..β, √(4 - x ^ 2) / (2 * Real.pi)) = ∫ x in α..β, 1 / (2 * Real.pi) * √(4 - x ^ 2) := by
      congr 1; funext x; ring
    rw [e]
    exact h
end TotallyRealModularity.ModularityStatementComparison
namespace TotallyRealModularity
theorem modEOf : ModEOf := ModularityStatementComparison.modE
theorem hw1 : EntireOfModular := ModularityStatementComparison.hw
theorem textbookModularityOfMain_holds : TextbookModularityOfMain := ModularityStatementComparison.textbookModularityOfMain_holds₂
end TotallyRealModularity
end
end
