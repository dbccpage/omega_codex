import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.TaylorWilesTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
namespace df1
variable {a : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem mem_of_lt (A : CompleteNoetherianLocalAlgebra E) (j : Pt A) {c : A.R} (h : ‖j c‖ < 1) : c ∈ maximalIdeal A.R := by
  by_contra hc
  obtain ⟨d, hd⟩ := (notMem_maximalIdeal.1 hc).exists_right_inv
  have h1 := congrArg (fun x => ‖j x‖) hd
  simp only [map_mul, norm_mul, map_one, norm_one] at h1
  have : ‖j c‖ * ‖j d‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (pt_le A j d)
  linarith

variable {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}

theorem constr (hR : Res F L T E ρb) {q : ℕ} {Qs : Fin q → Ideal Zb} {σ : Rep a (Ol l)}
    (hσ : GPt F L T ρb Qs σ) : ∃ (A : CompleteNoetherianLocalAlgebra E) (j : Pt A) (r : Rep a A.R), Function.Injective j ∧
      IsPt (Gal L) r (j : A.R →+* Ql l) σ ∧ IsLift E (Gal L) ρb (maximalIdeal A.R) r ∧
      Pol F L (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r ∧ UnrOut F L T Qs r := by
  have fd := hR.fd
  have hgen : IsHom (Gal L) (gen σ) := IsHom.push _ hσ.lift.1.1
  obtain ⟨E1, fd1, hE1⟩ := AutomorphicRepresentationsGL.LB.def_fld (k := L) (ρ := gen σ) ⟨hgen, hσ.lift.1.2⟩
  obtain ⟨A, j, hj, hjx⟩ := ptA fd (le_sup_left : E ≤ E ⊔ E1) inferInstance
  have hres : ∀ g ∈ Gal L, ∀ i k, ∃ o : OE E, rs E o = (ρb g).val i k ∧
      ‖(gen σ g).val i k - o‖ < 1 := fun g hg i k => by
    obtain ⟨o, ho⟩ := hR.ovr.2.2 g hg i k
    refine ⟨o, ho, ?_⟩
    let x : Ol l := (σ g).val i k
    let o' : Ol l := ⟨(o : Ql l), o.2.2⟩
    have h1 : residue (Ol l) x = (ρb g).val i k :=
      congrArg (fun u : GL (Fin a) (kl l) => u.val i k) (hσ.lift.2 g hg)
    have h2 : residue (Ol l) o' = rs E o := rfl
    have h3 : residue (Ol l) (x - o') = 0 := by rw [map_sub, h1, h2, ho, sub_self]
    have h4 := res_iff.1 h3
    have h5 : (gen σ g).val i k - (o : Ql l) = ((x - o' : Ol l) : Ql l) := rfl
    rw [h5]; exact h4
  have hE' : ∀ g ∈ Gal L, ∀ i k, (gen σ g).val i k ∈ E ⊔ E1 := fun g hg i k =>
    (le_sup_right : E1 ≤ E ⊔ E1) (hE1 g hg i k)
  have hent : ∀ g ∈ Gal L, ∀ i k, (gen σ g).val i k ∈ (j : A.R →+* Ql l).range := fun g hg i k => by
    obtain ⟨o, -, ho⟩ := hres g hg i k
    exact hjx _ (hE' g hg i k) o ho
  have hr0 : ∀ g, ∃ v : GL (Fin a) A.R, g ∈ Gal L →
      Matrix.GeneralLinearGroup.map (j : A.R →+* Ql l) v = gen σ g := fun g => by
    by_cases hg : g ∈ Gal L
    · obtain ⟨v, hv⟩ := mem_range_GL (f := (j : A.R →+* Ql l)) hj (gen σ g) (hent g hg)
        (fun i k => by rw [← LocalLiftingRing.IsHom.inv hgen hg]; exact hent _ ((Gal L).inv_mem hg) i k)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose r hr using hr0
  have hrv : ∀ g ∈ Gal L, ∀ i k, j ((r g).val i k) = (gen σ g).val i k := fun g hg i k =>
    congrArg (fun u : GL (Fin a) (Ql l) => u.val i k) (hr g hg)
  refine ⟨A, j, r, hj, fun g hg => hr g hg, ⟨IsHom.of_push hj hgen fun g hg => hr g hg, fun N => ?_,
    fun g hg i k => ?_⟩, fun s hs hs' g hg => hj ?_, fun P hP hO hQP g hg => ?_⟩
  · obtain ⟨U, hU, hU'⟩ := cont_of_rep hσ.lift.1 (N + 1)
    refine ⟨U, hU, fun g hg hgL i k => ?_⟩
    have h1 := mem_span_prime_pow_iff_norm_le.1 (hU' g hg hgL i k)
    set x := j (((r g).val - 1) i k)
    have hx : x = ((((σ g).val - 1) i k : Ol l) : Ql l) := by
      simp only [x, Matrix.sub_apply, map_sub, hrv g hgL]
      by_cases h : i = k <;> simp [h, Matrix.one_apply, gen] <;> rfl
    have hxE : x ∈ E ⊔ E1 := by
      simp only [x, Matrix.sub_apply, map_sub, hrv g hgL]
      refine sub_mem (hE' g hgL i k) ?_
      by_cases h : i = k <;> simp [h, Matrix.one_apply, one_mem, zero_mem]
    have hlE : ((l : Ql l) ^ N) ∈ E ⊔ E1 := pow_mem (by simpa using natCast_mem (E ⊔ E1) l) N
    have hl0 : (l : Ql l) ^ N ≠ 0 := pow_ne_zero _ l_ne
    obtain ⟨c, hc⟩ := hjx (x / (l : Ql l) ^ N) (div_mem hxE hlE) 0 (by
      rw [ZeroMemClass.coe_zero, sub_zero, norm_div, norm_pow, hx, div_lt_one (pow_pos (norm_pos_iff.2 l_ne) N)]
      calc _ ≤ ‖(l : Ql l)‖ ^ (N + 1) := h1
        _ < ‖(l : Ql l)‖ ^ N := pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 l_ne) norm_l N.lt_succ_self)
    have : ((r g).val - 1) i k = (l : A.R) ^ N * c := hj (by
      rw [map_mul, hc, map_pow, map_natCast, mul_div_cancel₀ _ hl0])
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (l_mem A) N)
  · obtain ⟨o, ho, h2⟩ := hres g hg i k
    refine ⟨o, mem_of_lt A j ?_, ho⟩
    rwa [map_sub, AlgHom.commutes, hrv g hg]
  · have e1 : ∀ h ∈ Gal L, j (r h).val.trace = (gen σ h).val.trace := fun h hh => by
      show (j : A.R →+* Ql l) (r h).val.trace = _
      rw [← tr_map]; exact congrArg (fun u : GL (Fin a) (Ql l) => u.val.trace) (hr h hh)
    rw [map_mul, map_pow, AlgHom.commutes, e1 _ (conj_mem hR.cm hs hs' hg), e1 _ ((Gal L).inv_mem hg)]
    exact hσ.pol s hs hs' g hg
  · refine map_inj (f := (j : A.R →+* Ql l)) hj ?_
    rw [hr g hg.2, map_one]
    simp [gen, hσ.unr P hP hO hQP g hg]
end df1
end PolarisedDeformation
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
namespace df1
variable {a : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem J_smul (A : CompleteNoetherianLocalAlgebra E) (j : Pt A) (x : A.R) (X : Matrix (Fin a) (Fin a) A.R) :
    (j : A.R →+* Ql l).mapMatrix (x • X) = j x • (j : A.R →+* Ql l).mapMatrix X := by
  ext i k; simp

variable {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q N : ℕ} {Q : TaylorWilesData₂ E q}

theorem key (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {σ : Rep a (Ol l)} {A : CompleteNoetherianLocalAlgebra E} {j : Pt A}
    {r : Rep a A.R} (hj : Function.Injective j) (hpt : IsPt (Gal L) r (j : A.R →+* Ql l) σ)
    (hL : IsLift E (Gal L) ρb (maximalIdeal A.R) r) (i : Fin q) {τ : G} (hτ : τ ∈ Ine (Q.P i) ⊓ Gal L)
    {c : Ql l} (hTW : IsTaylorWilesConditionIntegral L (Q.P i) (Q.φ i) (Q.α i : Ql l) σ τ c) :
    ∃ eA ψA, IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r eA ψA ∧ j (ψA τ) = c := by
  obtain ⟨eQ, ψQ, h1, h2, h3, h4, h5⟩ := hTW
  set J : Matrix (Fin a) (Fin a) A.R →+* Matrix (Fin a) (Fin a) (Ql l) := (j : A.R →+* Ql l).mapMatrix
  have hJ : Function.Injective J := fun X Y h => by ext i k; exact hj (congrFun (congrFun h i) k)
  have hJr : ∀ g ∈ Gal L, J (r g).val = (gen σ g).val := fun g hg => congrArg Units.val (hpt g hg)
  have hφ := phi_loc hR hQ i
  have hM : (rr A).mapMatrix (r (Q.φ i)).val = (ρb (Q.φ i)).val := congrArg Units.val (red_eq hL hφ.2)
  obtain ⟨eA, he, hc, hred, hun⟩ := ex_e A (r (Q.φ i)).val (ρb (Q.φ i)) hM (hQ.ss i) (Q.α i) (hQ.eig i)
  have hf : J eA = eQ := f_eq A j (r (Q.φ i)).val eA (Q.α i) he (hc _ (Commute.refl _)).symm hred hun eQ
    h1 (by rw [hJr _ hφ.2]; exact h2 _ hφ) (by rw [hJr _ hφ.2]; exact h5)
  obtain ⟨i0, k0, hu⟩ := ne_e A (r (Q.φ i)).val eA (ρb (Q.φ i)) hM (Q.α i) (hQ.eig i) hun
  let ψA : G → A.R := fun g => ((r g).val - 1 + eA) i0 k0 * ↑hu.unit⁻¹
  have hψ : ∀ g ∈ Ine (Q.P i) ⊓ Gal L, j (ψA g) = ψQ g := fun g hg => by
    have e0 : J ((r g).val - 1 + eA) = ψQ g • eQ := by
      rw [map_add, map_sub, map_one, hJr g hg.2, h3 g hg, hf]; abel
    have e1 : j (((r g).val - 1 + eA) i0 k0) = ψQ g * eQ i0 k0 := by
      have := congrFun (congrFun e0 i0) k0
      rw [Matrix.smul_apply, smul_eq_mul] at this
      exact this
    have e2 : j (eA i0 k0) * j (↑hu.unit⁻¹ : A.R) = 1 := by
      rw [← map_mul, IsUnit.mul_val_inv, map_one]
    have e3 : j (eA i0 k0) = eQ i0 k0 := congrFun (congrFun hf i0) k0
    simp only [ψA, map_mul, e1, mul_assoc, ← e3, e2, mul_one]
  have hTc : IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r eA ψA :=
    { idem := he
      comm := fun g hg => hJ (by rw [map_mul, map_mul, hJr g hg.2, hf]; exact h2 g hg)
      ine := fun g hg => hJ (by rw [hJr g hg.2, h3 g hg, map_add, map_sub, map_one, J_smul, hf, hψ g hg])
      red := hred
      unit := hun }
  exact ⟨eA, ψA, hTc, by rw [hψ τ hτ, h4]⟩

end df1

open df1 in
theorem D.pts : D.Pts := fun l a _ E F L T ρb q N Q σ τ c hR hQ hσ hτ hTW => by
  obtain ⟨A, j, r, hj, hpt, hL, polarization_condition, hunr⟩ := constr hR hσ
  choose eA ψA hT hc using fun i => key hR hQ hj hpt hL i (hτ i) (hTW i)
  refine ⟨A, j, r, hj, ⟨hL, polarization_condition, hunr, fun i => ⟨eA i, ψA i, hT i⟩⟩, hpt, fun i e ψ hT' => ?_⟩
  have he := tw_uniq hR hQ i hT' (hT i)
  have := (hT'.ine (τ i) (hτ i)).symm.trans ((hT i).ine (τ i) (hτ i))
  rw [he] at this
  rw [psi_eq (tw_ne hR hQ i hL (hT i)) this, hc i]

end PolarisedDeformation
end
section

open scoped Matrix TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
namespace df1

theorem dens_eq {H : Subgroup G} {Dn : Set G} {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {f g : G → Y} (hc : IsClosed (H : Set G)) (hf : ContinuousOn f H) (hg : ContinuousOn g H)
    (hDn : Dn ⊆ H) (hcl : (H : Set G) ⊆ closure Dn) (h : ∀ x ∈ Dn, f x = g x) :
    ∀ x ∈ H, f x = g x := fun x hx =>
  (closure_minimal (t := {x ∈ (H : Set G) | f x = g x}) (fun y hy => ⟨hDn hy, h y hy⟩)
    (hc.isClosed_eq hf hg) (hcl hx)).2

theorem dens_mem {H : Subgroup G} {Dn : Set G} {Y : Type} [TopologicalSpace Y] {f : G → Y}
    {S : Set Y} (hS : IsClosed S) (hc : IsClosed (H : Set G)) (hf : ContinuousOn f H)
    (hDn : Dn ⊆ H) (hcl : (H : Set G) ⊆ closure Dn) (h : ∀ x ∈ Dn, f x ∈ S) : ∀ x ∈ H, f x ∈ S :=
  fun x hx => (closure_minimal (t := (H : Set G) ∩ f ⁻¹' S) (fun y hy => ⟨hDn hy, h y hy⟩)
    (hf.preimage_isClosed_of_isClosed hc hS) (hcl hx)).2

theorem exists_basis_mem_of_iSup_eq_top {K V X ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    (bQ : Module.Basis ι K V) (W : X → Submodule K V) (hW : ⨆ x, W x = ⊤) :
    ∃ (B : Module.Basis ι K V) (xk : ι → X), ∀ k, B k ∈ W (xk k) := by
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent K (⋃ x, (W x : Set V))
  have : FiniteDimensional K V := Module.Finite.of_basis bQ
  let B0 := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp, ← Submodule.iSup_eq_span, hW])
  let B := B0.reindex (B0.indexEquiv bQ)
  have hB : ∀ k, ∃ x, B k ∈ W x := fun k => by
    have hm : B k ∈ s := by
      rw [show B k = ((B0.indexEquiv bQ).symm k : s) by simp [B, B0]]
      exact Subtype.prop _
    exact Set.mem_iUnion.1 (hs hm)
  choose xk hxk using hB
  exact ⟨B, xk, hxk⟩
end df1
end PolarisedDeformation
end
section

open scoped Matrix TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation

open df1 in
theorem D.hMext : D.HeckeOperatorsExtend := fun l a _ E L M _ _ _ _ X _ r W t Dn fd hDn hcl hr hW ht => by
  classical
  let b := Module.Free.chooseBasis (OE E) M
  let bQ := Algebra.TensorProduct.basis (Ql l) b
  let ι := Module.Free.ChooseBasisIndex (OE E) M
  obtain ⟨B, xk, hxk⟩ := exists_basis_mem_of_iSup_eq_top bQ W hW
  let τ : X → G → Ql l := fun x g => (gen (r x) g).val.trace
  have hτ : ∀ x, ContinuousOn (τ x) (Gal L) := fun x =>
    (continuous_id.matrix_trace).comp_continuousOn (hr x).2
  let P := bQ.toMatrix B
  let Pi := B.toMatrix bQ
  have hPP : P * Pi = 1 := bQ.toMatrix_mul_toMatrix_flip B
  let Op : G → Matrix ι ι (Ql l) := fun g => P * Matrix.diagonal (fun k => τ (xk k) g) * Pi
  have hOp : ContinuousOn Op (Gal L) := by
    have h1 : Continuous fun c : _ → Ql l => P * Matrix.diagonal c * Pi :=
      (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const
    exact h1.comp_continuousOn (continuousOn_pi.2 fun k => hτ (xk k))
  have hGc := isClosed_Gal L
  have hM : ∀ h ∈ Dn, (LinearMap.toMatrix b b (t h)).map (algebraMap (OE E) (Ql l)) = Op h :=
      fun h hh => by
    have e1 : LinearMap.toMatrix bQ bQ ((t h).baseChange (Ql l)) * P =
        P * Matrix.diagonal (fun k => τ (xk k) h) := by
      rw [linearMap_toMatrix_mul_basis_toMatrix]
      ext i k
      rw [LinearMap.toMatrix_apply, Matrix.mul_diagonal, ht h hh (xk k) (B k) (hxk k), map_smul]
      simp [P, τ, Module.Basis.toMatrix_apply, mul_comm]
    rw [← LinearMap.toMatrix_baseChange]
    simp only [Op]; rw [← e1, Matrix.mul_assoc, hPP, Matrix.mul_one]
  have hOE : ∀ g ∈ Gal L, ∀ i k, Op g i k ∈ (OE E : Set (Ql l)) := by
    have hS : IsClosed {A : Matrix ι ι (Ql l) | ∀ i k, A i k ∈ (OE E : Set (Ql l))} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun k =>
        (isCompact_coefficientRing fd).isClosed.preimage (continuous_id.matrix_elem i k)
    intro g hg
    exact dens_mem hS hGc hOp hDn hcl (fun h hh i k => by
      rw [← hM h hh]; exact (LinearMap.toMatrix b b (t h) i k).2) g hg
  let AOE : ∀ g, g ∈ Gal L → Matrix ι ι (OE E) := fun g hg i k => ⟨Op g i k, hOE g hg i k⟩
  let t' : G → Module.End (OE E) M := fun g =>
    if hg : g ∈ Gal L then Matrix.toLin b b (AOE g hg) else t g
  have hM' : ∀ g (hg : g ∈ Gal L),
      (LinearMap.toMatrix b b (t' g)).map (algebraMap (OE E) (Ql l)) = Op g := fun g hg => by
    simp only [t', dif_pos hg, LinearMap.toMatrix_toLin]; ext i k; rfl
  refine ⟨t', fun g hg => ?_, fun g hg x w hw => ?_, fun g hg n => ?_⟩
  · have hgL : g ∈ Gal L := hDn hg
    show (if hg' : g ∈ Gal L then Matrix.toLin b b (AOE g hg') else t g) = t g
    rw [dif_pos hgL]
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_toLin]
    ext i k
    exact (congrFun (congrFun (hM g hg) i) k).symm
  · have key : Op g *ᵥ ⇑(bQ.repr w) = τ x g • ⇑(bQ.repr w) := by
      refine dens_eq (f := fun g => Op g *ᵥ ⇑(bQ.repr w)) (g := fun g => τ x g • ⇑(bQ.repr w)) hGc
        ((continuous_id.matrix_mulVec continuous_const).comp_continuousOn hOp)
        ((hτ x).smul continuousOn_const) hDn hcl (fun h hh => ?_) g hg
      show Op h *ᵥ _ = _
      rw [← hM h hh, ← LinearMap.toMatrix_baseChange, LinearMap.toMatrix_mulVec_repr, ht h hh x w hw,
        map_smul]
      rfl
    apply bQ.repr.injective
    ext i
    have := congrFun key i
    rw [← hM' g hg, ← LinearMap.toMatrix_baseChange, LinearMap.toMatrix_mulVec_repr] at this
    rw [this, map_smul]; rfl
  · have hl : (0 : ℝ) < ‖(l : Ql l)‖ ^ n := pow_pos (norm_pos_iff.2 l_ne) n
    have h1 : ∀ᶠ g' in nhdsWithin g (Gal L), ∀ i k, ‖Op g' i k - Op g i k‖ < ‖(l : Ql l)‖ ^ n :=
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => by
        have hc : ContinuousWithinAt (fun g' => Op g' i k) (Gal L) g :=
          (continuous_id.matrix_elem i k).continuousAt.comp_continuousWithinAt (hOp g hg)
        simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hc _ hl
    refine ⟨_, eventually_nhdsWithin_iff.1 h1, fun g' hg' hg'L m => ?_⟩
    have hg'L' : g' ∈ Gal L := hg'L
    have hdiv : ∀ i k, ((l : OE E) ^ n) ∣ (AOE g' hg'L' - AOE g hg) i k := fun i k => by
      refine dvd_of_norm (by simpa using pow_ne_zero n l_ne) ?_
      have e : (((AOE g' hg'L' - AOE g hg) i k : OE E) : Ql l) = Op g' i k - Op g i k := rfl
      rw [e]
      simpa using (hg' hg'L i k).le
    choose C hC using hdiv
    refine ⟨Matrix.toLin b b (Matrix.of C) m, ?_⟩
    have e1 : AOE g' hg'L' - AOE g hg = ((l : OE E) ^ n) • Matrix.of C :=
      Matrix.ext fun i k => by rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hC i k]
    show (if h : g' ∈ Gal L then Matrix.toLin b b (AOE g' h) else t g') m -
      (if h : g ∈ Gal L then Matrix.toLin b b (AOE g h) else t g) m = _
    rw [dif_pos hg'L', dif_pos hg, ← LinearMap.sub_apply, ← map_sub, e1, map_smul,
      LinearMap.smul_apply]
end PolarisedDeformation
end
