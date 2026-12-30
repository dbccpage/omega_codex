import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField Filter RamanujanSelberg Matrix
open SemidirectProduct (inr rightHom)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂
open GeneralLinearForms.LanglandsGroupStatements (IsFr Fits s_fr)

namespace Artin
variable {K : Type} [Field K] [NumberField K] (r : Artin K)

theorem mem_frobenius (Q : Pl r.N) (j : ℕ) (σ) : σ ∈ r.frobenius Q j ↔ IsFr Q (Twisted.placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ := by
  simp only [frobenius, Finset.mem_filter_univ]
  rfl

def Exact (P : Isobaric K) : Prop := ∀ (Q : Pl r.N) a,
  Satake P (Q.under (𝓞 K)) a ↔ (∀ σ ∈ r.frobenius Q 0, r.ρ σ = 1) ∧ ∀ σ ∈ r.frobenius Q 1, unitaryMatrixEigenvalues (r.ρ σ) = a

variable {r} (A : IsobaricSumProperties K) {P : Isobaric K}
include A

theorem Exact.fits (h : r.Exact P) : ∀ᶠ v in cofinite, Fits r.ρ v (P.roots v) := (A.has P).1.2.mono fun v k => by
  rintro Q rfl g
  obtain ⟨a, b⟩ := (h Q _).1 ((A.sat ..).1 k)
  exact ⟨fun e => a g (by rwa [mem_frobenius, pow_zero]), fun e => b g (by rwa [mem_frobenius, pow_one])⟩

omit A in
theorem fits_eq {γ δ : Pl K → Multiset ℂ} (h : ∀ᶠ v in cofinite, Fits r.ρ v (γ v)) (k : ∀ᶠ v in cofinite, Fits r.ρ v (δ v)) : γ =ᶠ[cofinite] δ := by
  filter_upwards [h, k] with v a b
  obtain ⟨Q, rfl⟩ := (s_fr K r.N).onto v
  obtain ⟨σ, e⟩ := (s_fr K r.N).ex Q
  exact ((a Q rfl σ).2 e).symm.trans ((b Q rfl σ).2 e)

theorem Exact.unique (h : r.Exact P) (Q : Isobaric K) (k : r.Exact Q ∨ ∀ᶠ v in cofinite, Fits r.ρ v (Q.roots v)) : Q = P :=
  A.foundations.unique Q P (fits_eq (k.elim (·.fits A) id) (h.fits A))

theorem exact_of (s : (MainTheorems₃.bare K r.N).SatLift (r.ρ.comp rightHom) P.toIsobaricSumUnshifted) : r.Exact P := fun Q a => by
  have s' (σ) (h : σ ∈ r.frobenius Q 1) := s Q (fun i => i.elim) (inr σ) (fun i => i.elim) ⟨(r.mem_frobenius ..).1 h, fun i => i.elim⟩ a
  obtain ⟨σ, h⟩ := (s_fr K r.N).ex Q
  rw [← pow_one (Ideal.absNorm _), ← mem_frobenius] at h
  simp only [← A.sat, r.mem_frobenius Q 0, pow_zero]
  exact ⟨fun k => ⟨((s' σ h).1 k).2, fun τ e => ((s' τ e).1 k).1.symm⟩, fun k => (s' σ h).2 ⟨(k.2 σ h).symm, k.1⟩⟩

theorem Exact.gives {R B} (sa : MainTheorems₃.StrongArtin R B K) (po : MainTheorems₃.PolesOfArtin K) (h : r.Exact P) (cu : P.card = 1 → Simple fun σ => (r.ρ σ).val) : r.Gives P := by
  obtain ⟨Y, γ, T, hY, rk, s, fa, -, hl, W, ir⟩ := sa r.N r.d r.ρ
  have fit := hY.2.mono fun v => (s v _).1
  have e := fits_eq (h.fits A) fit
  obtain ⟨card, rank, lr, -⟩ := A.max P Y γ hY e
  refine ⟨rank ▸ rk, h, fun Q j hj => lr ▸ fa Q j _ hj (r.mem_frobenius Q j), congrFun ((Main.Top.exact_transfers_aux_one K).1 _ _ _ _ (A.has P).2.2 hl e),
    ⟨cu, fun k => card ▸ (ir k.2).1 k.1⟩, fun u => ?_⟩
  rw [← A.pole P γ _ T e W, (po r.N r.d r.ρ γ _ T fit W).1, Multiset.count_replicate]
  simp only [eq_comm, fixedDim]

end Artin

theorem s_artin : St_artin := fun S g da F _ _ r => by
  have A := S.sum F
  choose l gal _ lift using fun ε => da F r.N (MainTheorems₃.bare F r.N) (fun i => i.elim) ε fun i => i.elim
  choose P s tr using fun ε => lift ε _ (r.ρ.comp rightHom) (continuous_const (y := r.ρ 1))
  have ex ε := Artin.exact_of A (s ε)
  let ε₀ := S.M.ε r.N
  refine ⟨P ε₀, (ex ε₀).gives A (S.par.strongArtin F) (MainTheorems₃.MaassForms₂.polesArtin S.t F) fun c => ?_, fun Q k => (ex ε₀).unique A Q (k.imp_left (·.unramified)), fun ε z σ h => ?_⟩
  · have lc : IsLocallyConstant fun z => (l ε₀ z).right := IsLocallyConstant.iff_isOpen_fiber.2 fun τ => by
      convert (Local.LLifts.isOpen S.M (ε₀.comp (τ : r.N →+* r.N)) ε₀).preimage continuous_subtype_val using 1
      exact Set.ext fun z => AlgEquiv.ext_iff.trans (forall_congr' fun a => by rw [← gal]; exact ε₀.injective.eq_iff.symm)
    obtain ⟨d, k⟩ := (((g F).bijection _).cuspidal _ _ ⟨(r.ρ.comp rightHom).comp (l ε₀), (lc.comp r.ρ).continuous⟩ fun z => (tr ε₀ z).symm).1 c
    exact ⟨d, fun V hV => k V fun z => hV _⟩
  · have m : z ∈ S.L.sub (ε.comp (algebraMap F r.N)) := Subgroup.mem_iInf.2 fun a => (h _).symm.trans (congrArg ε (σ.commutes a))
    rw [(ex ε).unique A _ (.inl (ex ε₀)), ← tr ε ⟨z, m⟩, show σ = (l ε ⟨z, m⟩).right from AlgEquiv.ext fun a => ε.injective ((h a).trans (gal ε ⟨z, m⟩ a).symm)]
    rfl

end GeneralLinearForms.MainStatements₂
