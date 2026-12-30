import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.GlobalPolarParts
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.SimpleZeroParameters
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K

section
variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ} {o : Fin d ≃ J} {M Z U₀ : Set (J → ℂ)} {α α' : Frac J}
  {F F' : (J → ℂ) → ℂ} {a a' : Fin d → (J → ℂ) → ℂ} {L : Submodule ℤ (J → ℂ)}

theorem IsPres.lift (h : IsPres o M Z α U₀ F a) : ∃ b : J → natAlg M U₀, a = fun i => (b (o i)).1 :=
  let ⟨_, e, _, r⟩ := h.reg; Fr.lift o fun i => (r i).mem_natAlg e

theorem IsPres.pol {a : J → natAlg M U₀} (h : IsPres o M Z α U₀ F fun i => a (o i)) (u : IsAff L U₀) {x} (hx : x ∈ Z) :
    Fr.Pol (Fr.gr u (h.subset hx) ⟨F, h.mem⟩) (Fr.gr u (h.subset hx) ∘ a) (α x) := (Fr.polar_gr u _ ⟨F, h.mem⟩ a).1 (h.polar x hx)

theorem IsPres.unique (h : IsPres o M Z α U₀ F a) (h' : IsPres o M Z α' U₀ F a) : α = α' := by
  obtain ⟨L, -, u, -⟩ := h.reg
  obtain ⟨a, rfl⟩ := h.lift
  ext x v
  by_cases hx : x ∈ Z
  · rw [(h.pol u hx).2, (h'.pol u hx).2]
  · rw [h.support x hx, h'.support x hx]

theorem IsPres.add (h : IsPres o M Z α U₀ F a) (h' : IsPres o M Z α' U₀ F' a) (c : ℂ) :
    IsPres o M Z (c • α + α') U₀ (c • F + F') a := by
  obtain ⟨L, -, u, -⟩ := h.reg
  obtain ⟨a, rfl⟩ := h.lift
  refine ⟨h.reg, add_mem (Subalgebra.smul_mem _ h.mem c) h'.mem, h.subset, h.zeros, fun x hx =>
    (Fr.polar_gr (M := M) u (h.subset hx) (c • (⟨F, h.mem⟩ : natAlg M U₀) + ⟨F', h'.mem⟩) a).2 ⟨(h.pol u hx).1, fun v => ?_⟩,
    fun x hx => by simp [h.support x hx, h'.support x hx]⟩
  rw [_root_.map_add, _root_.map_smul, add_mul, smul_mul_assoc, LinearMap.map_add, LinearMap.map_smul, ← (h.pol u hx).2, ← (h'.pol u hx).2]; rfl

theorem IsPres.transform (h : IsPres o M Z α U₀ F a) (h' : IsPres o M Z α' U₀ F' a') (C : Matrix (Fin d) (Fin d) ((J → ℂ) → ℂ))
    (hC : ∀ i j, C i j ∈ natAlg M U₀) (e : ∀ i, EqOn (a' i) ((C *ᵥ a) i) U₀) : IsPres o M Z α U₀ (F * C.det) a' := by
  obtain ⟨L, -, u, -⟩ := h.reg
  obtain ⟨a, rfl⟩ := h.lift
  obtain ⟨b, rfl⟩ := h'.lift
  let D : Matrix J J (natAlg M U₀) := of fun i j => ⟨_, hC (o.symm i) (o.symm j)⟩
  rw [← show D.det.1 = C.det from ((natAlg M U₀).val.map_det D).trans (det_submatrix_equiv_self o.symm C)]
  refine ⟨h'.reg, mul_mem h.mem D.det.2, h.subset, h'.zeros, fun x hx =>
    (Fr.polar_gr u (h.subset hx) (⟨F, h.mem⟩ * D.det) b).2 ⟨(h'.pol u hx).1, fun v => ?_⟩, h.support⟩
  rw [(h.pol u hx).2, _root_.map_mul (Fr.gr u _), AlgHom.map_det, mul_right_comm]
  refine ((h'.pol u hx).1.transform (funext fun j => ?_) _).symm
  have : Fr.gr u (h.subset hx) ((D *ᵥ a) j) = Fr.gr u (h.subset hx) (b j) :=
    Fr.gm_eq.2 ((u.isOpen.eventually_mem (h.subset hx)).mono fun z hz => by
      simpa [mulVec, dotProduct, ← o.sum_comp, D] using (e (o.symm j) hz).symm)
  simpa [mulVec, dotProduct] using this

theorem IsPres.pow (h : IsPres o M Z α U₀ F a) (r : ℕ) : IsPres o M Z α U₀ (F * ∏ i, a i ^ r) fun i => a i ^ (r + 1) := by
  obtain ⟨L, e, u, ra⟩ := h.reg
  obtain ⟨a, rfl⟩ := h.lift
  rw [show ∏ i, (a (o i)).1 ^ r = (∏ j, a j ^ r).1 by simp [← o.prod_comp]]
  refine ⟨⟨L, e, u, fun i => (Fr.RegularSubalgebra M u).pow_mem (x := a (o i)) (ra i) _⟩, mul_mem h.mem (Subtype.prop _), h.subset,
    by simpa using h.zeros, fun x hx => (Fr.polar_gr u (h.subset hx) (⟨F, h.mem⟩ * ∏ j, a j ^ r) (a ^ (r + 1))).2 ?_, h.support⟩
  obtain ⟨p, q⟩ := h.pol u hx
  simp only [Function.comp_def, Pi.pow_apply, _root_.map_pow, _root_.map_mul, map_prod]
  exact ⟨p.pow _, fun v => by rw [q, mul_right_comm]; exact (p.res_pow r _).symm⟩

theorem IsPres.of_zero (h : IsPres o M Z 0 U₀ F a) : ∃ (r : ℕ) (G : Fin d → (J → ℂ) → ℂ),
    (∀ i, G i ∈ natAlg M U₀) ∧ EqOn (F * ∏ i, a i ^ r) (∑ i, G i * a i ^ (r + 1)) U₀ := by
  obtain ⟨L, rfl, u, ra⟩ := h.reg
  obtain ⟨a, rfl⟩ := h.lift
  obtain ⟨r, G, e⟩ := Fr.nat_zero u ⟨F, h.mem⟩ a (o.surjective.forall.2 ra) fun x hx z => h.polar x (h.zeros x hx fun _ => z _)
  exact ⟨r, fun i => G (o i), fun _ => Subtype.prop _, fun z hz => by simpa [← o.prod_comp, ← o.sum_comp] using e ⟨z, hz⟩⟩

theorem Polar.push {x : J → ℂ} (h : Polar o F a x (α x)) (hF : AnalyticAt ℂ F x) (ha : ∀ i, AnalyticAt ℂ (a i) x) (γ : GL J ℂ) :
    Polar o (fun z => F (γ⁻¹.val *ᵥ z)) (fun i z => a i (γ⁻¹.val *ᵥ z)) (γ.val *ᵥ x) (push γ α (γ.val *ᵥ x)) := by
  obtain ⟨a, rfl⟩ := Fr.lift (S := (· ∈ Fr.AnalyticAtSubalgebra x)) o (a := a) ha
  have e : γ⁻¹.val *ᵥ γ.val *ᵥ x = x := by rw [mulVec_mulVec, γ.inv_mul, one_mulVec]
  exact Fr.push_polar (Q := α (γ⁻¹.val *ᵥ γ.val *ᵥ x)) ⟨F, hF⟩ a (by rwa [e]) γ

theorem exists_isPres (hU : IsAff L U₀) (ha : ∀ i, IsReg L U₀ (a i)) (s : Finset (J → ℂ))
    (hZ : Z = {z | ∃ x ∈ s, z - x ∈ L}) (hz : Z = {z | z ∈ U₀ ∧ ∀ i, a i z = 0})
    (hi : ∀ x ∈ s, LinearIndependent ℂ fun i => fderiv ℂ (a i) x) {φ : (J → ℂ) → ℂ} (hφ : ∀ l, ∀ b ∈ L, φ (l + b) = φ l)
    (h0 : ∀ l ∉ Z, φ l = 0) (e e' : J → ℕ) : ∃ F, IsPres o (tors L) Z (fun l u => φ l * ∏ j, u j ^ e j * star (l j) ^ e' j) U₀ F
      fun i => a i ^ (∑ j, e j + 1) := by
  classical
  obtain ⟨a, rfl⟩ := Fr.lift (S := (· ∈ natAlg (tors L) U₀)) o fun i => (ha i).mem_natAlg rfl
  obtain ⟨t, ts, inj, im⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := L.mkQ) s (s.image L.mkQ) (by simpa using surjOn_image _ _)
  have m := fun x (hx : x ∈ t) => hz.subset (show x ∈ Z from hZ ▸ ⟨x, ts hx, by simp⟩)
  obtain ⟨F, hF⟩ := Fr.exists_polar (o := o) hU a (o.surjective.forall.2 ha) t (fun x hx => (m x hx).1)
    (fun x a y b c => inj a b ((Submodule.Quotient.eq L).2 c)) (fun x hx => o.surjective.forall.2 (m x hx).2)
    (fun x hx => (linearIndependent_equiv o).1 (hi x (ts hx))) φ e e'
  refine ⟨F, ⟨L, rfl, hU, fun i => (Fr.RegularSubalgebra _ hU).pow_mem (x := a (o i)) (ha i) _⟩, F.2, fun _ a => (hz.subset a).1,
    by simp +contextual [hz], fun z mz => ?_, fun x hx => by ext; simp [h0 x hx]⟩
  obtain ⟨y, hy, k⟩ := hZ.subset mz
  obtain ⟨x, hx, k'⟩ := Finset.mem_image.1 (im.superset (Finset.mem_image_of_mem _ hy))
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ L, x + l = z := ⟨_, sub_mem k ((Submodule.Quotient.eq L).1 k'), by simp⟩
  convert hF x hx l hl using 2
  rw [hφ x l hl, Finset.prod_mul_distrib]; ring

end

namespace CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
  {Z : Set (n → Af k)}

theorem exists_presents (hZ : X.IsFin Z) {φ : (n → Af k) → ℂ} (hφ : IsSchwartz Z φ) :
    ∃ S ⊆ Z, IsCompact S ∧ IsOpen S ∧ ∀ e, ∃ F a, X.Presents Z S (X.frac φ e) F a := by
  obtain ⟨L, S, U, a, h, hS, hN⟩ := FrCM.exists_std hZ hφ.compact (FrCM.tsupport_subset hφ) (FrCM.periodic hφ)
  refine ⟨S, h.subset, h.compact, h.isOpen, fun e => ?_⟩
  obtain ⟨s, hs, hi⟩ := h.simple
  obtain ⟨F, hF⟩ := exists_isPres (o := X.ord n) (φ := Function.extend (emb X.Φ) (φ ∘ X.co) 0) h.aff h.reg s hs h.zeros hi
    (fun l b hb => by
      obtain ⟨b, rfl⟩ : b ∈ X.M n := h.tors ▸ mem_tors hb
      by_cases hl : ∃ x, emb X.Φ x = l
      · obtain ⟨x, rfl⟩ := hl
        rw [← _root_.map_add, X.emb_injective.extend_apply, X.emb_injective.extend_apply]
        simpa using hN b hb (X.co x)
      · rw [Function.extend_apply' _ _ _ hl, Function.extend_apply' _ _ _ fun ⟨x, e⟩ => hl ⟨x - b, by simp [e]⟩]; rfl)
    (fun l h0 => by
      by_cases hl : ∃ x, emb X.Φ x = l
      · obtain ⟨x, rfl⟩ := hl
        rw [X.emb_injective.extend_apply]
        exact image_eq_zero_of_notMem_tsupport (f := φ) fun m => h0 ⟨x, hS m, rfl⟩
      · exact Function.extend_apply' _ _ _ hl)
    (fun a => e a.1 a.2) fun a => e a.1 (ComplexEmbedding.conjugate a.2.1)
  have P := h.nb.param_pow (fun i => (h.reg i).mem_natAlg h.tors) h.param
  rw [h.tors] at hF
  obtain ⟨L, hL, c, hc, rfl⟩ := h.nb
  exact ⟨_, _, P _, L, hL, c, F, _, hc, hF, rfl, rfl⟩

theorem exists_values (hZ : X.IsFin Z) {μ} (hμ : X.IsResidue Z μ) : ∃ t, X.HasValues Z μ t := by
  suffices H : ∃ t : Frac (n × X.Φ) →ₛₗ[X.ι] ℂ_[p], ∀ α v, (∃ S ⊆ Z, IsCompact S ∧ ∃ U F a, FrCM.IsChartGenericFibre X Z U ∧ FrCM.Par X Z a ∧
      IsPres (X.ord n) (X.M n) (emb X.Φ '' (X.co ⁻¹' S)) α U F a ∧ FrCM.val X μ F a = v) → v = t α by
    refine H.imp fun t H => ?_
    rintro S hS hc - α _ _ ⟨P, L, hL, c, F, a, hc', h, rfl, rfl⟩
    exact H _ _ ⟨S, hS, hc, _, F, a, ⟨L, hL, c, hc', rfl⟩, P, h, rfl⟩
  refine FrCM.exists_semilinear _ _ ?_ ?_
  · rintro c α _ α' _ ⟨S₁, l₁, c₁, U₁, F₁, a₁, n₁, P₁, h₁, rfl⟩ ⟨S₂, l₂, c₂, U₂, F₂, a₂, n₂, P₂, h₂, rfl⟩
    obtain ⟨L, S, U, b, h, hS, -⟩ := FrCM.exists_std hZ (c₁.union c₂) (union_subset l₁ l₂) univ_mem
    have N := h.nb.inter hZ (n₁.inter hZ n₂)
    obtain ⟨s, hs, hi⟩ := h.simple
    obtain ⟨F₀, h₀⟩ := exists_isPres (o := X.ord n) (φ := 0) h.aff h.reg s hs h.zeros hi (by simp) (by simp) 0 0
    simp only [h.tors, Pi.zero_apply, Finset.sum_const_zero, zero_add, pow_one] at h₀
    replace h₀ := N.move h₀ inter_subset_left subset_rfl h.subset
    have P := N.param_pow (FrCM.den_mem h₀) h.param
    have key {S' α U' F a} (g : IsPres (X.ord n) (X.M n) (emb X.Φ '' (X.co ⁻¹' S')) α U' F a) (Q : FrCM.Par X Z a)
        (lS : S' ⊆ S₁ ∪ S₂) (lU : U₁ ∩ U₂ ⊆ U') : ∀ᶠ r : ℕ in atTop, ∃ F',
        IsPres (X.ord n) (X.M n) (emb X.Φ '' (X.co ⁻¹' S)) α (U ∩ (U₁ ∩ U₂)) F' (fun i => b i ^ (r + 1)) ∧
          FrCM.val X μ F' (fun i => b i ^ (r + 1)) = FrCM.val X μ F a := by
      replace g := N.move g (inter_subset_right.trans lU) (lS.trans hS) h.subset
      refine (FrCM.eventually_pow g.reg h₀.reg fun z hz e => (h.zeros.le (g.zeros z hz e)).2).mono fun r ⟨C, hC, e⟩ => ?_
      exact ⟨_, g.transform (h₀.pow r) C hC e,
        N.transform hμ Q (P r) (FrCM.den_mem g) (FrCM.den_mem (h₀.pow r)) g.mem C hC e⟩
    obtain ⟨r, ⟨G₁, g₁, e₁⟩, G₂, g₂, e₂⟩ :=
      ((key h₁ P₁ subset_union_left inter_subset_left).and (key h₂ P₂ subset_union_right inter_subset_right)).exists
    exact ⟨S, h.subset, h.compact, _, _, _, N, P r, g₁.add g₂ c, by rw [N.linear hμ (P r) g₁.mem g₂.mem, e₁, e₂]⟩
  · rintro _ ⟨S, -, -, U, F, a, N, P, h, rfl⟩
    obtain ⟨r, G, hG, e⟩ := h.of_zero
    exact N.vanish hμ P (FrCM.den_mem h) h.mem hG e

end CMTypeData
end ArtinSoluble.Z.K
