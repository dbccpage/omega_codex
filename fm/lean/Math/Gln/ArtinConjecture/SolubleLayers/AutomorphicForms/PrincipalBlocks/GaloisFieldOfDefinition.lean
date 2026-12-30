import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PrincipalBlocks.Defs
namespace ArtinSoluble.X.PrincipalBernsteinBlock
variable {F : Type} [Field F] [NumberField F] {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)} {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

namespace Conj
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {G M Y Y' : Type} [Group G] [Group M] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y'] (γ : ℂ ≃+* ℂ)
  {π : Representation ℂ G V} {τ : Representation ℂ G W} (T : V →ₛₗ[γ.toRingHom] W)

theorem subquotient_of_semilinear {ρ : Representation ℂ G Y} {ρ' : Representation ℂ G Y'} (b : Function.Surjective T) (e : ∀ g x, T (π g x) = τ g (T x))
    (S : Y →ₛₗ[γ.toRingHom] Y') (S' : Y' →ₛₗ[γ.symm.toRingHom] Y) (i : ∀ y, S' (S y) = y) (eS : ∀ g y, S (ρ g y) = ρ' g (S y))
    (h : LocalHarmonicAnalysis.Jac.SubQ ρ π) : LocalHarmonicAnalysis.Jac.SubQ ρ' τ := by
  obtain ⟨A, U, a, s, c⟩ := h
  have : RingHomSurjective γ.toRingHom := ⟨γ.surjective⟩
  obtain ⟨U', hU⟩ : ∃ U' : Y' →ₗ[ℂ] W, ∀ y, U' (S y) = T (U y) :=
    ⟨⟨⟨fun y => T (U (S' y)), fun _ _ => by rw [S'.map_add, U.map_add, T.map_add]⟩, fun c y => by
      change T (U (S' (c • y))) = c • T (U (S' y))
      rw [S'.map_smulₛₗ, U.map_smul, T.map_smulₛₗ]
      exact congrArg (· • T (U (S' y))) (γ.apply_symm_apply c)⟩, fun y => congrArg (fun y => T (U y)) (i y)⟩
  refine ⟨A.map S, U', ?_, eq_top_iff.2 (b.forall.2 fun x _ => ?_), ?_⟩
  · rintro g _ ⟨y, m, rfl⟩; exact ⟨_, a g y m, eS g y⟩
  · obtain ⟨y, m, rfl⟩ := s.ge (Submodule.mem_top (x := x))
    exact ⟨_, ⟨y, m, rfl⟩, hU y⟩
  · rintro g _ ⟨y, m, rfl⟩; rw [← eS, hU, hU, c g y m, e]

theorem exists_semi {ι : Type} (B : Module.Basis ι ℂ Y) : ∃ a : Y →ₛₗ[γ.toRingHom] Y, ∀ y i, B.repr (a y) i = γ (B.repr y i) := by
  obtain ⟨a, h⟩ : ∃ a : Y → Y, ∀ y i, B.repr (a y) i = γ (B.repr y i) :=
    ⟨fun y => B.repr.symm ((B.repr y).mapRange γ γ.map_zero), by simp⟩
  exact ⟨⟨⟨a, fun _ _ => B.ext_elem (by simp [h])⟩, fun _ _ => B.ext_elem (by simp [h])⟩, h⟩

theorem subquotient_induced_conj [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [IsTopologicalGroup M]
    (b : Function.Surjective T) (e : ∀ g x, T (π g x) = τ g (T x))
    {j : M →* G} {U : Subgroup G} {σ σ' : Representation ℂ M Y} (h : ∀ m, ∃ c : ℂ, ∀ y, σ m y = c • y ∧ σ' m y = γ c • y)
    (m : LocalHarmonicAnalysis.Jac.SubQ (leviInducedRepresentation j U σ) π) : LocalHarmonicAnalysis.Jac.SubQ (leviInducedRepresentation j U σ') τ := by
  choose c h using h
  have B := Module.Free.chooseBasis ℂ Y
  have k (γ : ℂ ≃+* ℂ) (σ σ' : Representation ℂ M Y) (h : ∀ (a : Y →ₛₗ[γ.toRingHom] Y) m y, a (σ m y) = σ' m (a y)) :
      ∃ S : leviInductionSpace j U σ →ₛₗ[γ.toRingHom] leviInductionSpace j U σ', ∀ f g i, B.repr ((S f).1 g) i = γ (B.repr (f.1 g) i) := by
    obtain ⟨a, ha⟩ := exists_semi γ B
    exact ⟨⟨⟨fun f => ⟨fun g => a (f.1 g), f.2.1.comp a, fun m u hu g => by simp only [f.2.2 m u hu, h]⟩,
      fun x y => Subtype.ext (funext fun g => a.map_add (x.1 g) (y.1 g))⟩, fun c x => Subtype.ext (funext fun g => a.map_smulₛₗ c (x.1 g))⟩, fun _ _ => ha _⟩
  obtain ⟨S, hS⟩ := k γ σ σ' fun a m y => by rw [(h _ _).1, (h _ _).2]; exact a.map_smulₛₗ _ _
  obtain ⟨S', hS'⟩ := k γ.symm σ' σ fun a m y => by
    rw [(h _ _).1, (h _ _).2, a.map_smulₛₗ]; exact congrArg (· • a y) (γ.symm_apply_apply (c m))
  exact subquotient_of_semilinear γ T b e S S' (fun f => Subtype.ext <| funext fun g => B.ext_elem fun i => by rw [hS', hS, γ.symm_apply_apply])
    (fun g f => Subtype.ext <| funext fun x => B.ext_elem fun i => (hS (leviInducedRepresentation j U σ g f) x i).trans (hS f (x * g) i).symm) m

theorem exists_scalar (h : Module.finrank ℂ V = 1) (π : Representation ℂ G V) : ∃ c : G →* ℂˣ, ∀ g x, π g x = (c g : ℂ) • x :=
  ⟨(LinearMap.det.comp π).toHomUnits, fun g x => by
    obtain ⟨c, e, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h (π g)
    simp [e, h]⟩

theorem exists_leviChar {𝔤 : SymplecticTransfer.Fam n v} (h : Princ 𝔤 {z | γ z = z}) : ∃ c : G4.LL 𝔤 →* ℂˣ,
    (∀ l y, G4.dl 𝔤 l y = (c l : ℂ) • y) ∧ ∀ l, (∀ i, ‖(l i).val.det‖ = 1) → γ (c l) = c l := by
  choose c hc using fun i => exists_scalar (h.line i) (𝔤.δ i).π
  obtain ⟨C, hC⟩ : ∃ C : G4.LL 𝔤 →* ℂˣ, ∀ l, (C l : ℂ) = ∏ i, (c i (l i) : ℂ) :=
    ⟨∏ i, (c i).comp (Pi.evalMonoidHom _ i), by simp⟩
  refine ⟨C, fun l y => ?_, fun l u => ?_⟩
  · induction y using PiTensorProduct.induction_on with
    | smul_tprod a x => simp only [map_smul, G4.dl_tprod_eq_tprod_apply, hc, hC, MultilinearMap.map_smul_univ]; exact smul_comm _ _ _
    | add a b ha hb => rw [map_add, ha, hb, smul_add]
  rw [hC, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : Subsingleton (𝔤.β.B i) := ⟨fun a b => Subtype.ext (h.borel (a.2.trans b.2.symm))⟩
  obtain ⟨z, hz, e⟩ := h.val i (l i) (mem_integralGL_iff_norm_det.2 ⟨fun a b => by
    obtain rfl := Subsingleton.elim a b
    have := (u i).le
    rwa [Matrix.det_eq_elem_of_subsingleton _ a] at this, u i⟩)
  have := (𝔤.δ i).irr.1
  obtain ⟨x, hx⟩ := exists_ne (0 : (𝔤.δ i).V)
  rwa [show (c i (l i) : ℂ) = z from smul_left_injective ℂ hx ((hc i _ x).symm.trans (LinearMap.congr_fun e x))]

theorem exists_modulus (𝔤 : SymplecticTransfer.Fam n v) : ∃ d : G4.LL 𝔤 →* ℂˣ, (∀ l, (LocalHarmonicAnalysis.Jac.dl (StandardLeviDatum 𝔤) 0 (m0 𝔤))⁻¹ (eE 𝔤 l) = d l) ∧
    ∀ l, (∀ i, ‖(l i).val.det‖ = 1) → d l = 1 := by
  have h : ∀ m ∈ (StandardLeviDatum 𝔤).G0, (LocalHarmonicAnalysis.Jac.dl (StandardLeviDatum 𝔤) 0 (m0 𝔤))⁻¹ m = 1 := fun _ => dl_inv_eq_one_of_mem_G0
  generalize (LocalHarmonicAnalysis.Jac.dl (StandardLeviDatum 𝔤) 0 (m0 𝔤))⁻¹ = χ at h
  refine ⟨χ.comp (eE 𝔤).toMonoidHom, fun _ => rfl, fun l u => ?_⟩
  have := eL_of_norm_det_eq_one (hb0 𝔤) u
  exact show χ (eE 𝔤 l) = 1 from h _ this

theorem exists_inducing {𝔤 : SymplecticTransfer.Fam n v} (h : Princ 𝔤 {z | γ z = z}) : ∃ c : G4.LL 𝔤 →* ℂˣ,
    (∀ z l (y : 𝔤.Y), nS (StandardLeviDatum 𝔤) 0 (m0 𝔤) (sz 𝔤 z) (eE 𝔤 l) y = ((auxChoiceValue 𝔤 z l).1 * (c l).1) • y) ∧
    ∀ l, (∀ i, ‖(l i).val.det‖ = 1) → γ (c l) = c l := by
  obtain ⟨c, hc, fix⟩ := exists_leviChar γ h
  obtain ⟨d, hd, d1⟩ := exists_modulus 𝔤
  refine ⟨d * c, fun z l y => ?_, fun l u => by rw [MonoidHom.mul_apply, d1 l u, one_mul, fix l u]⟩
  simp only [LocalHarmonicAnalysis.Jac.nS, LocalHarmonicAnalysis.Jac.tw_apply, sz_apply, hd, MulEquiv.symm_apply_apply, hc, coe_chz_eq_prod_norm_det_pow, smul_smul, MonoidHom.mul_apply, Units.val_mul]
  rw [mul_left_comm]

theorem exists_unr {𝔤 : SymplecticTransfer.Fam n v} (a c : G4.LL 𝔤 →* ℂˣ) (h : ∀ l : G4.LL 𝔤, (∀ i, ‖(l i).val.det‖ = 1) → (a l).1 = 1 ∧ γ (c l) = c l) :
    ∃ z, ∀ l, (auxChoiceValue 𝔤 z l).1 * (c l).1 = γ ((a l).1 * (c l).1) := by
  obtain ⟨z, hz⟩ := unr_prod (β := 𝔤.β) ((Units.map (γ : ℂ →* ℂ)).comp (a * c) / c) fun l u => Units.ext (by simp [h l u])
  exact ⟨z, fun l => by rw [coe_chz_eq_prod_norm_det_pow, ← hz]; simp⟩

theorem exists_point {𝔤 : SymplecticTransfer.Fam n v} (h : Princ 𝔤 {z | γ z = z}) (z) : ∃ z', ∀ m, ∃ c : ℂ, ∀ y : 𝔤.Y,
    nS (StandardLeviDatum 𝔤) 0 (m0 𝔤) (sz 𝔤 z) m y = c • y ∧ nS (StandardLeviDatum 𝔤) 0 (m0 𝔤) (sz 𝔤 z') m y = γ c • y := by
  obtain ⟨c, k, fix⟩ := exists_inducing γ h
  obtain ⟨z', hz⟩ := exists_unr γ (auxChoiceValue 𝔤 z) c fun l u => ⟨by simp [coe_chz_eq_prod_norm_det_pow, u], fix l u⟩
  refine ⟨z', fun m => ?_⟩
  obtain ⟨l, rfl⟩ := (eE 𝔤).surjective m
  exact ⟨(auxChoiceValue 𝔤 z l).1 * (c l).1, fun y => ⟨k z l y, (k z' l y).trans (congrArg (fun t : ℂ => t • y) (hz l))⟩⟩

end Conj

theorem inFam_conj {𝔤 : SymplecticTransfer.Fam n v} (sc : 𝔤.IsSupercuspidalFamily₂) (γ : ℂ ≃+* ℂ) (h : Princ 𝔤 {z | γ z = z}) {π : Representation ℂ (GL (Fin n) (v.adicCompletion F)) V}
    {τ : Representation ℂ (GL (Fin n) (v.adicCompletion F)) W} (T : V →ₛₗ[γ.toRingHom] W) (b : Function.Bijective T)
    (e : ∀ g x, T (π g x) = τ g (T x)) (m : InFam 𝔤 π) : InFam 𝔤 τ :=
  m.elim fun z m => (Conj.exists_point γ h z).imp fun _ k => Conj.subquotient_induced_conj γ T b.2 e k m

end ArtinSoluble.X.PrincipalBernsteinBlock
