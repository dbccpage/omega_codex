import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.ReferenceTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.EulerProductComparison
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.N.B
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem nu_eq_of {x : Pt} {z z' : ℂ} (h : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) = ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z')) : nu x z = nu x z' :=
  MonoidHom.ext fun a => Units.ext (by rw [BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, h])
theorem nu_norm {x : Pt} {z : ℂ} (h : z.re = 0) (u : x.Kˣ) : ‖(nu x z u : ℂ)‖ = 1 := by
  rw [BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, norm_zpow, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _)]
  simp [h]
theorem support_twist_isobaric (I : In) (A : Isob k) (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport (twI χ A) v = (isobaricSupport A v).map (tw (lch χ v)) := by
  simp only [isobaricSupport, twI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π _ => ?_
  obtain ⟨-, -, -, d, -, -, -, t, -⟩ := I.glob k π.rk π.f v π.2
  show supp (localComponentClass (π.f.tw χ) v) = _
  rw [(t χ).1, supp_tw (BaseChangeAndInduction.continuous_heckeChar_localChar χ v) (d.symm ▸ π.2)]
theorem sup_add (Y : Isob k) (m : ℕ) (o : CF k) (v : AutomorphicTensorProduct.Pl k) (e : Cl (ptV k v)) (ho : supp (localComponentClass o.f v) = {e}) :
    isobaricSupport (Y + Multiset.replicate m o) v = isobaricSupport Y v + Multiset.replicate m e := by
  simp only [isobaricSupport, Multiset.add_bind]
  congr 1
  induction m with
  | zero => simp
  | succ m ih => simp only [Multiset.replicate_succ, Multiset.cons_bind, ih, ho, Multiset.singleton_add]
theorem sup_eq (I : In) {Y : Isob k} {v : AutomorphicTensorProduct.Pl k} (hs : SphI Y v) {n : ℕ} (m : ℕ) (ζ : Fin n → ℂ)
    (h : satI Y v + Multiset.replicate m 1 = ms fun i => (SymplecticTransfer.qv v : ℂ) ^ (-ζ i)) :
    isobaricSupport Y v + Multiset.replicate m (BaseChangeAndInduction.ch 1) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (nu _ (ζ i)) := by
  set r : ℂ → Cl (ptV k v) := fun y => BaseChangeAndInduction.ch (nu _ (if h : ∃ z : ℂ, y = (SymplecticTransfer.qv v : ℂ) ^ (-z) then h.choose else 0)) with hr
  have r_eq : ∀ z : ℂ, r ((SymplecticTransfer.qv v : ℂ) ^ (-z)) = BaseChangeAndInduction.ch (nu _ z) := fun z => by
    have ex : ∃ z' : ℂ, (SymplecticTransfer.qv v : ℂ) ^ (-z) = (SymplecticTransfer.qv v : ℂ) ^ (-z') := ⟨z, rfl⟩
    simp only [hr, dif_pos ex]
    exact congrArg ch (nu_eq_of (x := ptV k v) ex.choose_spec.symm)
  have one1 : (BaseChangeAndInduction.ch 1 : Cl (ptV k v)) = BaseChangeAndInduction.ch (nu _ 0) := by rw [BaseChangeAndInduction.nu_zero]
  have gM : ∀ e ∈ isobaricSupport Y v + Multiset.replicate m (BaseChangeAndInduction.ch 1), r (gv _ e) = e := fun e me => by
    rcases Multiset.mem_add.1 me with me | me
    · obtain ⟨z, rfl⟩ := exists_eq_ch_nu_of_mem_supI I hs e me
      rw [gv_ptV_ch_nu_eq_qv_cpow, r_eq]
    · rw [Multiset.eq_of_mem_replicate me, one1, gv_ptV_ch_nu_eq_qv_cpow, r_eq]
  have gN : ∀ e ∈ Finset.univ.val.map fun i => BaseChangeAndInduction.ch (nu (ptV k v) (ζ i)), r (gv _ e) = e := fun e me => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 me
    rw [gv_ptV_ch_nu_eq_qv_cpow, r_eq]
  have hM : (isobaricSupport Y v + Multiset.replicate m (BaseChangeAndInduction.ch 1)).map (gv _) = (Finset.univ.val.map fun i => BaseChangeAndInduction.ch (nu (ptV k v) (ζ i))).map (gv _) := by
    rw [Multiset.map_add, Multiset.map_replicate, ← isobaric_satake_eq_map_support I Y v hs, one1, gv_ptV_ch_nu_eq_qv_cpow, Multiset.map_map]
    simp only [neg_zero, Complex.cpow_zero, Function.comp, gv_ptV_ch_nu_eq_qv_cpow]
    exact h
  have a1 : ((isobaricSupport Y v + Multiset.replicate m (BaseChangeAndInduction.ch 1)).map (gv _)).map r = isobaricSupport Y v + Multiset.replicate m (BaseChangeAndInduction.ch 1) := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl gM).trans (Multiset.map_id' _)
  have a2 : ((Finset.univ.val.map fun i => BaseChangeAndInduction.ch (nu (ptV k v) (ζ i))).map (gv _)).map r =
      Finset.univ.val.map fun i => BaseChangeAndInduction.ch (nu (ptV k v) (ζ i)) := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl gN).trans (Multiset.map_id' _)
  rw [← a1, hM, a2]
end UnitaryConverseTheorem.N.B
namespace UnitaryConverseTheorem.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData UnitaryConverseTheorem.N.B
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem tNB : NonvanishingPartB := by
  intro I hA hB hC k _ _ hU n T Y l χ ζ φ n1 uY rY fχ sY ζ0 hsat hφ hst
  have uχ : UH χ := AutomorphicTensorProduct.Ar.unitary_hecke_of_finite_order fχ
  set o : CF k := cf (Hecke.one k).cusp one_pos with ho
  have uo : o.f.Unitary := AutomorphicTensorProduct.Ar.unitary_cusp_hecke_one
  set Ys : Isob k := Y + Multiset.replicate (n - rank Y) o with hYs
  have uYs : AutomorphicTensorProduct.Unit Ys := fun ρ m => by
    rcases Multiset.mem_add.1 m with m | m
    · exact uY ρ m
    · rw [Multiset.eq_of_mem_replicate m]; exact uo
  have rYs : ∀ ρ ∈ Ys, ρ.rk ≤ n := fun ρ m => by
    rcases Multiset.mem_add.1 m with m | m
    · exact (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem CF.rk m)).trans rY
    · rw [Multiset.eq_of_mem_replicate m]; exact n1
  have uX : AutomorphicTensorProduct.Unit (twI χ Ys) := fun π m => by
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 m
    exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary ρ.f χ uχ (uYs ρ hρ)
  have hr : ∀ π ∈ twI χ Ys, π.rk ≤ n := fun π m => by
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 m
    exact rYs ρ hρ
  have hc : ∀ v i, Continuous (cz χ ζ v i) ∧ ∀ u, ‖(cz χ ζ v i u : ℂ)‖ = 1 := fun v i =>
    ⟨cont_mul (nu_cont _) (BaseChangeAndInduction.continuous_heckeChar_localChar χ v.1), fun u => by
      show ‖((nu _ (ζ v i) u : ℂˣ) : ℂ) * ((lch χ v.1 u : ℂˣ) : ℂ)‖ = 1
      rw [norm_mul, nu_norm (ζ0 v i), BaseChangeAndInduction.norm_localCharacter_eq_one uχ, one_mul]⟩
  have ho1 : ∀ v, supp (localComponentClass o.f v) = {BaseChangeAndInduction.ch 1} := fun v => by
    show supp (localComponentClass (Hecke.one k).cusp v) = _
    have l1 : lch (Hecke.one k) v = 1 := MonoidHom.ext fun x => (Hecke.loc_apply (Hecke.one k) v x).trans rfl
    rw [AutomorphicTensorProduct.InducedTypeExistence.localComponentClass_hecke, l1, (cuspidal_charClass continuous_const).supp]
  have hS : ∀ v : SymplecticTransfer.Pf k T.S, isobaricSupport (twI χ Ys) v.1 = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (cz χ ζ v i) := fun v => by
    rw [support_twist_isobaric I, hYs, sup_add Y _ o v.1 _ (ho1 v.1), sup_eq I (sY v.1 v.2) _ _ (hsat v), Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp, twist_charClass, cz]
    exact congrArg BaseChangeAndInduction.ch (MonoidHom.ext fun u => mul_comm _ _)
  obtain ⟨g, κ, H⟩ := B.core I hA hC T l _ uX hr hφ hc hS
  refine ⟨⟨g, κ, fun τ z hz => let ⟨f, h, _⟩ := H τ z hz; ⟨_, h⟩⟩, fun τ z hz hL ρ hρ P Pd ε f J df lf => ?_⟩
  obtain ⟨f₀, hfe, hf⟩ := H τ z hz
  have e0 := hL _ _ hfe
  have m : cf (ρ.f.tw χ) ρ.2 ∈ twI χ Ys := Multiset.mem_map.2 ⟨ρ, Multiset.mem_add.2 (.inl hρ), rfl⟩
  have nz : f₀ (cf (ρ.f.tw χ) ρ.2) (1 / 2) ≠ 0 := fun e => e0 (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, m, e⟩))
  obtain ⟨P₀, Pd₀, ε₀, J₀, df₀, lf₀⟩ := hf _ m
  have N0 : 0 < 2 * n + 1 := Nat.succ_pos _
  have eP : P₀ = P := funext fun v => by
    have d₀ := gammaData_localComponentClass I τ (ρ.f.tw χ) N0 ρ.2 (J₀ v)
    have d := gammaData_localComponentClass I τ (ρ.f.tw χ) N0 ρ.2 (J v)
    rw [← lp_eq (standardAddChar_good v) d₀, lp_eq (standardAddChar_good v) d]
  subst eP
  have d1 : Differentiable ℂ (1 : ℂ → ℂ) := differentiable_const (1 : ℂ)
  have := AutomorphicTensorProduct.Ar.completedLFunction_cross_mul_eq d1 d1 df df₀ lf lf₀ (1 / 2)
  simp only [Pi.one_apply, mul_one] at this
  rwa [this]
end UnitaryConverseTheorem.N
