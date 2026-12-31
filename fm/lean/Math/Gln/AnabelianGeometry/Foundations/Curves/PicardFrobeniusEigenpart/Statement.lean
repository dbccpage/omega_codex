import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobeniusEigenpart.CompositeAutomorphism
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem aeval_apply_mem_addSubgroup_of_invariant {G : Type} [AddCommGroup G] (H : AddSubgroup G) (T : Module.End ℤ G) (hT : ∀ x ∈ H, T x ∈ H) :
    ∀ (q : Polynomial ℤ) (x : G), x ∈ H → Polynomial.aeval T q x ∈ H := by
  have hpow : ∀ n : ℕ, ∀ x ∈ H, (T ^ n) x ∈ H := by
    intro n; induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hT _ (ih x hx)
  intro q x hx
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact zsmul_mem (hpow n x hx) c

theorem sub_one_sq_eq_aeval_X_sub_one_sq {G : Type} [AddCommGroup G] (T : Module.End ℤ G) :
    ((T - 1) ^ 2 : Module.End ℤ G) = Polynomial.aeval T ((Polynomial.X - 1) ^ 2 : Polynomial ℤ) := by
  simp

def PicardFrobeniusEigenpartVanishing : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (γ : Au l) (ζ : ConstantPreservingAut₃ Ω F) (e : Polynomial ℤ) (gE : (Module.End ℚ_[l] E.toSv.Z)ˣ) (s z : Module.End ℚ_[l] S.Z) n u u' N,
  Ac b.j k₀ τ → k₀.1 ≤ k.1 → IsInertiaElement₄ k₀ γ → IsInverseFrobeniusPowerLift k γ 0 → M.ActsWithinComponentClasses k τ → IsRationalDualBasisFamily (n := n) M k τ a u u' N → OnK ζ 1 → ζ.σ M.t = M.t → (τ γ).σ M.t = M.t →
  (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * ζ.σ = ζ.σ * (τ σ).σ) → E.C.LiftsCoefficientMap E.C γ ρ gE.1.toAddMonoidHom →
  (∀ y x, X.PicardSequenceMapsTo y x → X.PicardSequenceMapsTo (Pic.push (τ γ) ∘ y) (s x) ∧ X.PicardSequenceMapsTo (Pic.push ζ ∘ y) (z x)) →
  (∀ j ∈ InducedHomLattice X E, ∀ x, S.at x 0 = 0 → ∀ w : Module.End ℚ_[l] S.Z, w = Polynomial.aeval z e →
    j (w (s (s x))) - 2 • gE.1 (j (w (s x))) + gE.1 (gE.1 (j (w x))) = 0) →
  ∀ (φ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i)), (∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → φ ⟨df Q Q', h⟩ = Pi.single i (df W W')) →
  ∀ (x : Pic Ω F) (hx : Polynomial.aeval ((Pic.push ζ).toIntLinearMap : Module.End ℤ _) e
    (((((Pic.push (τ γ)).toIntLinearMap : Module.End ℤ _) - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x) ∈ M.SameComponentClasses), x ∈ M.SameComponentClasses →
    ∀ i (u₀ : PtL a (M.Fb i)), pu a u₀ (φ ⟨_, hx⟩ i) = 0

theorem apply_pow_eq_pow_apply_of_intertwine {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] (j : Ω →+* ℂ_[l]) (g : Ω ≃+* Ω) (γ : Au l)
    (h : ∀ c, j (g c) = γ (j c)) : ∀ n : ℕ, ∀ c, j ((g ^ n) c) = (γ ^ n) (j c) := by
  intro n; induction n with
  | zero => intro c; rfl
  | succ n ih => intro c; rw [pow_succ', RingAut.mul_apply, h, ih, pow_succ', RingAut.mul_apply]

theorem IL_of_Kc_RD_PY_FB (hK : PicardFrobeniusEigenpartVanishing) (hRD : ReductionOfClasses) (hPY : AuxiliaryPrimeStatement) (hFB : ArtinSchreierPicard.FrobeniusLiftExists₂) : CoverLatticeStatement := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ γ ζ e p J gE s z n u u' N
    hA0 hk0 hIn hWm hSr hBl hζ1 hζt hγt hp hpl hcomm hLf hInz hform
  have hRa : M.IsRationalAction k τ := X.pl.1
  have hA := hRa.1
  have hF : IsFunField Ω F := hA.ff.2.1
  have : IsAlgClosed Ω := hA.ff.1
  have hl : l.Prime := Fact.out
  have hS : IsSupersingularParameter l ε a := E.ok.2.1
  set Zm : Module.End ℤ (Pic Ω F) := (Pic.push ζ).toIntLinearMap with hZm
  set Gm : Module.End ℤ (Pic Ω F) := (Pic.push (τ γ)).toIntLinearMap with hGm
  have hγ0 : IsIsometryFixingField k₀ γ := hIn.1
  have hZP : ∀ x ∈ M.SameComponentClasses, Zm x ∈ M.SameComponentClasses := push_mem_Pm b M ζ (fun c => ⟨c, by simpa using hζ1 c, Iff.rfl⟩) hζt
  have hGP : ∀ x ∈ M.SameComponentClasses, Gm x ∈ M.SameComponentClasses := push_mem_Pm b M (τ γ) (galois_preserves_integral_constants b k₀ τ hA0 γ hγ0) hγt
  have hWP : ∀ x ∈ M.SameComponentClasses, Polynomial.aeval Zm e (((Gm - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x) ∈ M.SameComponentClasses := by
    intro x hx
    refine aeval_apply_mem_addSubgroup_of_invariant M.SameComponentClasses Zm hZP e _ ?_
    rw [sub_one_sq_eq_aeval_X_sub_one_sq]; exact aeval_apply_mem_addSubgroup_of_invariant M.SameComponentClasses Gm hGP _ x hx
  obtain ⟨ρR, C, hρR, -⟩ := hRD l Ω κ F b M
  obtain ⟨c0, hc0⟩ := hPY l Ω κ F b M k τ a ε p J ρR hRa hS hp hpl hρR
  obtain ⟨σa, f0, hf0, hσa, hfra⟩ := (hFB l).1 k
  have hσ4 : IsIsometryFixingField k (σa ^ 4) := gk_pow₃ k σa hσa 4
  have hfr4 : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖(σa ^ 4) c - c ^ l ^ (f0 * 4)‖ < 1 := norm_pow_apply_sub_frobenius_pow_lt_one σa f0 hσa.1 hfra 4
  let A : ℕ → ℕ → ConstantPreservingAut₃ Ω F := fun i j => CompositeAutomorphism (AutomorphismPower ζ i) (AutomorphismPower (τ γ) j)
  obtain ⟨J', hJ'⟩ : ∃ J' : Finset F, J' = (Finset.range (e.natDegree + 1) ×ˢ Finset.range 3).biUnion
    (fun q => J.image (A q.1 q.2).σ.symm) := ⟨_, rfl⟩
  obtain ⟨Nf, hNf, hfix⟩ := exists_pow_fixes_finset b.j k τ hA (σa ^ 4) hσ4 J'
  obtain ⟨σ, hσdef⟩ : ∃ σ : Au l, σ = (σa ^ 4) ^ Nf := ⟨_, rfl⟩
  rw [← hσdef] at hfix
  obtain ⟨f', hf'def⟩ : ∃ f' : ℕ, f' = f0 * Nf := ⟨_, rfl⟩
  have hf' : 0 < f' := hf'def ▸ Nat.mul_pos hf0 hNf
  have hσ : IsIsometryFixingField k σ := hσdef ▸ gk_pow₃ k _ hσ4 Nf
  have hfr : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (4 * f')‖ < 1 := by
    intro c hc; rw [show 4 * f' = f0 * 4 * Nf by rw [hf'def]; ring, hσdef]
    exact norm_pow_apply_sub_frobenius_pow_lt_one (σa ^ 4) (f0 * 4) hσ4.1 hfr4 Nf c hc
  obtain ⟨gγ, hgγ, hgγj⟩ := exists_ringEquiv_onK_galois b.j k₀ τ hA0 γ hγ0
  obtain ⟨g, hg, hgj⟩ := exists_ringEquiv_onK_galois b.j k τ hA σ hσ
  have hγ1 : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖γ c - c ^ l ^ 0‖ < 1 := fun c hc => by
    have := hWm.2.2 c hc; simpa using this
  have hγj : ∀ j : ℕ, (∀ w, ‖(γ ^ j) w‖ = ‖w‖) ∧ ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖(γ ^ j) c - c‖ < 1 := by
    intro j
    refine ⟨fun w => (gk_pow₃ k₀ γ hγ0 j).1 w, fun c hc => ?_⟩
    have := norm_pow_apply_sub_frobenius_pow_lt_one γ 0 hWm.1 hγ1 j c hc
    simpa using this
  have hAk : ∀ i j, OnK (A i j) ((gγ ^ j).trans (1 ^ i)) := fun i j =>
    OnK_comp _ _ _ _ (OnK_pow ζ 1 hζ1 i) (OnK_pow (τ γ) gγ hgγ j)
  have hAj : ∀ i j c, b.j (((gγ ^ j).trans (1 ^ i)) c) = (γ ^ j) (b.j c) := fun i j c => by
    rw [RingEquiv.trans_apply, one_pow]; exact apply_pow_eq_pow_apply_of_intertwine b.j gγ γ hgγj j c
  have hAp : ∀ i j y, Pic.push (A i j) y = (Zm ^ i * Gm ^ j) y := fun i j y => by
    change Pic.push (CompositeAutomorphism _ _) y = _
    rw [pic_push_comp, push_automorphismPower, push_automorphismPower, Module.End.mul_apply]
  have hW : ∀ v, HasDegreeZeroRepresentative v → Polynomial.aeval Zm e (((Gm - 1) ^ 2 : Module.End ℤ (Pic Ω F)) (Pic.push (τ σ) v)) -
      (l ^ (2 * f')) • Polynomial.aeval Zm e (((Gm - 1) ^ 2 : Module.End ℤ (Pic Ω F)) v) ∈ ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J := by
    intro v hv
    refine aeval_sub_one_sq_sub_smul_mem _ Zm Gm (Pic.push (τ σ)).toIntLinearMap _ e v fun i hi j hj => ?_
    have := push_push_sub_pow_smul_mem b.j J (A i j) (τ σ) _ g (γ ^ j) σ (hAk i j) (hAj i j) hg hgj (hγj j).1 (hγj j).2 hσ.1 f' hf' hfr
      (fun w hw => hfix _ (hJ' ▸ Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, Finset.mem_range.2 hj⟩,
        Finset.mem_image_of_mem _ hw⟩)) v hv
    rw [hAp, hAp] at this
    exact this
  obtain ⟨m, hmdef⟩ : ∃ m : ℤ, m = (p : ℤ) ^ c0 * ((l : ℤ) ^ (2 * f') - 1) := ⟨_, rfl⟩
  have hm : m ≠ 0 := by
    rw [hmdef]; refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) ?_
    have : (1 : ℤ) < (l : ℤ) ^ (2 * f') := one_lt_pow₀ (by exact_mod_cast hl.one_lt) (by omega)
    omega
  refine ⟨m.natAbs.factorization p, fun x m0 hx => ?_⟩
  have hxZ : HasDegreeZeroRepresentative x := torsion_Z0_of_nsmul_eq_zero hF x (p ^ m0) (pow_pos hp.pos _) hx
  obtain ⟨x', hx'def⟩ : ∃ x' : Pic Ω F, x' = Pic.push (τ σ) x - x := ⟨_, rfl⟩
  have hx'P : x' ∈ M.SameComponentClasses := hx'def ▸ push_sub_self_mem M k τ hSr σ hσ x
  have htor : ∀ y : Pic Ω F, p ^ m0 • y = 0 → p ^ m0 • Polynomial.aeval Zm e (((Gm - 1) ^ 2 : Module.End ℤ (Pic Ω F)) y) = 0 :=
    fun y hy => by rw [← map_nsmul, ← map_nsmul, hy, map_zero, map_zero]
  have hx't : p ^ m0 • x' = 0 := by rw [hx'def, smul_sub, ← map_nsmul, hx, map_zero, sub_zero]
  have hPYx := hc0 ⟨_, hWP x' hx'P⟩ m0 (Subtype.ext (by
      simp only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero]; exact htor x' hx't))
    (fun i u₀ => hK l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ γ ζ e gE s z n u u' N hA0 hk0 hIn hWm hSr hBl hζ1 hζt hγt
      hcomm hLf hInz hform ρR hρR x' (hWP x' hx'P) hx'P i u₀)
  have hE := hW x hxZ
  have e1 : Polynomial.aeval Zm e (((Gm - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x') = Polynomial.aeval Zm e (((Gm - 1) ^ 2 : Module.End ℤ (Pic Ω F)) (Pic.push (τ σ) x)) -
      Polynomial.aeval Zm e (((Gm - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x) := by
    rw [hx'def, map_sub, map_sub]
  have hmx : m • Polynomial.aeval Zm e (((Gm - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x) ∈ ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J := by
    have e2 : m • Polynomial.aeval Zm e (((Gm - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x) =
        p ^ c0 • Polynomial.aeval Zm e (((Gm - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x') - p ^ c0 • (Polynomial.aeval Zm e (((Gm - 1) ^ 2 : Module.End ℤ (Pic Ω F)) (Pic.push (τ σ) x)) -
          (l ^ (2 * f')) • Polynomial.aeval Zm e (((Gm - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x)) := by
      rw [e1, hmdef]
      simp only [← natCast_zsmul, smul_sub, smul_smul]
      push_cast
      module
    rw [e2]; exact sub_mem hPYx (nsmul_mem hE _)
  exact pow_factorization_smul_mem_of_smul_mem (ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J) hp m hm _ hmx (htor x hx)
end PadicSections.G.LocalCurveModels
