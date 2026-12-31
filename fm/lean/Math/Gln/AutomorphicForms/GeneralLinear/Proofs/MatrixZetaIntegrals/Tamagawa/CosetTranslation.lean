import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Tamagawa.BorelSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem fs_smul (hc : AdelicAnalysis.St_cmp) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) {ω : GL (Fin n) (kv v) → ℂ}
    (hR : ∀ x ∈ KO v n, ∀ g, ω (g * x) = ω g) (X : ℂ) {g : GL (Fin n) (kv v)} (hg : g ∈ KO v n)
    (x : GL (Fin n) (kv v) ⧸ KO v n) :
    BorelCosetSummand X ω (g • x) = if MatrixZetaIntegrals.Inv x.out then ω (g * x.out) * X ^ od (GeneralLinearGroup.det x.out).val else 0 := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (g * x.out)
  have e : (g • x).out = g * x.out * h.1 := by
    have : g • x = (QuotientGroup.mk (g * x.out) : GL (Fin n) (kv v) ⧸ KO v n) := by
      conv_lhs => rw [← QuotientGroup.out_eq' x]
      rfl
    rw [this, hh]
  have hI : MatrixZetaIntegrals.Inv (g * x.out * h.1) ↔ MatrixZetaIntegrals.Inv x.out := (inv_mul_right hc h.2).trans (inv_mul_left hc hg)
  have hω : ω (g * x.out * h.1) = ω (g * x.out) := hR h.1 h.2 _
  have hod : od (GeneralLinearGroup.det (g * x.out * h.1)).val = od (GeneralLinearGroup.det x.out).val := by
    rw [map_mul, map_mul, od_units_mul_eq_add hm, od_units_mul_eq_add hm, GindikinKarpelevichZonalFunction.order_det_of_mem_integralGL _ h.2, GindikinKarpelevichZonalFunction.order_det_of_mem_integralGL _ hg]
    ring
  unfold BorelCosetSummand
  rw [e]
  simp only [hI, hω, hod]

theorem countable_inv (h1 : NumberFieldPlaces.St_q1) (hc : AdelicAnalysis.St_cmp) (hiwa : SymmetricFunctions.LocalIwasawaDecomposition₃) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) (hherm : MatrixZetaIntegrals.St_herm)
    {ϖ : (kv v)ˣ} (hU : Unif v ϖ) : Set.Countable {x : GL (Fin n) (kv v) ⧸ KO v n | MatrixZetaIntegrals.Inv x.out} := by
  choose U _ hUm using fun l : Fin n → ℕ => hherm k v n ϖ l hU
  refine Set.Countable.mono (fun x hx => ?_) (Set.countable_iUnion fun l => (U l).finite_toSet.countable)
  obtain ⟨m, ⟨y, κ, hy, hκ, e⟩, -⟩ := hiwa k v n ϖ hU x.out
  have hm0 := type_nonneg h1 hc hm hU hx hy hκ m e
  refine Set.mem_iUnion.2 ⟨fun j => (m j).toNat, ?_⟩
  show x ∈ (U _ : Set _)
  rw [Finset.mem_coe, ← QuotientGroup.out_eq' x]
  refine (hUm _ x.out).2 ⟨hx, y, κ, hκ, hy, ?_⟩
  rw [e]
  congr 3
  funext j
  rw [← zpow_natCast, Int.toNat_of_nonneg (hm0 j)]

theorem orbit_fin (hcos : SymmetricFunctions.St_cos) {ϖ : (kv v)ˣ} (hU : Unif v ϖ) {i : ℕ} (hi : i ≤ n) :
    (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (kv v)) : GL (Fin n) (kv v) ⧸ KO v n)).Finite := by
  obtain ⟨U, -, hbij⟩ := hcos k v n i ϖ hU hi
  rw [← hbij.image_eq]
  refine Set.Finite.image _ (Set.Finite.subset (Set.finite_iUnion fun I : Finset (Fin n) =>
    (Set.finite_singleton I).prod (U I).finite_toSet) (fun x hx => Set.mem_iUnion.2 ⟨x.1, ?_⟩))
  exact ⟨rfl, hx.2⟩

theorem sph_sub (hcos : SymmetricFunctions.St_cos) {ϖ : (kv v)ˣ} (hU : Unif v ϖ) {a : Multiset ℂ} {ω ω' : GL (Fin n) (kv v) → ℂ}
    (h : Sph ϖ a ω) (h' : Sph ϖ a ω') : Sph ϖ a (ω - ω') := by
  refine ⟨fun x hx g => by simp [h.1 x hx g, h'.1 x hx g], fun i hi g => ?_⟩
  simp only [Pi.sub_apply]
  rw [finsum_mem_sub_distrib _ _ (orbit_fin hcos hU hi), h.2 i hi g, h'.2 i hi g]
  ring

end GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum
