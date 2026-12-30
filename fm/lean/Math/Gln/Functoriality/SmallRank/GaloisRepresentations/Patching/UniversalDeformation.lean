import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.PointsAsLifts
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.ResidualData
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.FramedRing
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.UniversalFramedLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.UniversalDeformation
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
namespace LI
open _root_.PolarisedDeformation
export _root_.PolarisedDeformation (One TaylorWilesData₂)
namespace df1
open _root_.PolarisedDeformation.df1
export _root_.PolarisedDeformation.df1 (conj_mem gal_le)
variable {a : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l}
variable {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q N : ℕ} {Q : TaylorWilesData₂ E q}
theorem phi_loc (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) (i : Fin q) : Q.φ i ∈ loc L (Q.P i) :=
  ⟨(frob_loc hR.cm.tr.1 (hQ.max i) (hQ.frob i)).1,
    (hQ.split i (frob_loc hR.cm.tr.1 (hQ.max i) (hQ.frob i))).1⟩
theorem tw_ne (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) (i : Fin q) {A : CompleteNoetherianLocalAlgebra E} {r : Rep a A.R}
    {e : Matrix (Fin a) (Fin a) A.R} {ψ : G → A.R} (hL : IsLift E (Gal L) ρb (maximalIdeal A.R) r)
    (hT : IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ) : ∃ i j, IsUnit (e i j) :=
  ne_e A (r (Q.φ i)).val e (ρb (Q.φ i)) (congrArg Units.val (red_eq hL (phi_loc hR hQ i).2)) (Q.α i)
    (hQ.eig i) hT.unit
theorem tw_uniq (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) (i : Fin q) {A : CompleteNoetherianLocalAlgebra E} {r : Rep a A.R}
    {e e' : Matrix (Fin a) (Fin a) A.R} {ψ ψ' : G → A.R} (h1 : IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ)
    (h2 : IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e' ψ') : e = e' :=
  uniq_e A h1.idem h2.idem
    (Commute.sub_left (h1.comm _ (phi_loc hR hQ i)) (Algebra.commute_algebraMap_left _ _))
    (Commute.sub_left (h2.comm _ (phi_loc hR hQ i)) (Algebra.commute_algebraMap_left _ _))
    h1.red h2.red h1.unit h2.unit
end df1
open _root_.PolarisedDeformation.df1 hiding constr key phi_loc tw_ne tw_uniq in
open _root_.RankTwoModularityLifting.LI.df1 in
theorem D.tWb : D.TWb := fun l a _ E F L T ρb q N Q A r hR hQ => by
  have fd := hR.cm.tr.1
  have hLF := gal_le hR.cm
  have hφ := phi_loc hR hQ
  refine ⟨fun hG => ?_, fun hG => ?_⟩
  · have hb : ∀ (B : CompleteNoetherianLocalAlgebra E) (f : A.R →ₐ[OE E] B.R) (β : GL (Fin a) B.R) (r' : Rep a B.R), One B β →
        (∀ g ∈ Gal L, push (f : A.R →+* B.R) r g = cj β r' g) → PolarisedTaylorWilesLift F L T ρb Q B r' :=
      fun B f β r' hβ h => {
        lift := lift_tr f β hG.lift hβ h
        pol := fun s hs hs' g hg => by
          have := congrArg f (hG.pol s hs hs' g hg)
          rw [map_mul, map_pow, AlgHom.commutes] at this
          rw [val_eq_Phi_of_push_eq_cj f β h (conj_mem hR.cm hs hs' hg), val_eq_Phi_of_push_eq_cj f β h ((Gal L).inv_mem hg), Phi_apply,
            Phi_apply, Matrix.trace_units_conj', Matrix.trace_units_conj', tr_map, tr_map]
          exact this
        unr := fun P hP hO hQP g hg => by
          rw [eq_inv_mul_push_mul f β h hg.2]; simp [LocalLiftingRing.push, hG.unr P hP hO hQP g hg]
        tw := fun i => by
          obtain ⟨e, ψ, hT⟩ := hG.tw i
          exact ⟨_, _, tw_tr f β hT (hφ i).2 h⟩ }
    refine ⟨fun i e ψ hT τ hτ => ⟨?_, fun B f β r' e' ψ' hβ h hT' => ?_⟩, hb, fun y => ?_⟩
    · obtain ⟨i0, j0, hu⟩ := tw_ne hR hQ i hG.lift hT
      have hρ1 : ρb τ = 1 := hR.unr _ (hQ.max i) (hQ.out i) (fun j => j.elim0) τ hτ
      have h2 : rr A ((r τ).val i0 j0) = (ρb τ).val i0 j0 :=
        congrArg (fun u : GL (Fin a) (kl l) => u.val i0 j0) (red_eq hG.lift hτ.2)
      rw [hT.ine τ hτ, hρ1] at h2
      have key : rr A (ψ τ - 1) * rr A (e i0 j0) = 0 := by
        have h3 : rr A ((1 - e + ψ τ • e) i0 j0) = rr A ((1 : Matrix (Fin a) (Fin a) A.R) i0 j0) := by
          rw [h2, Units.val_one]; by_cases hij : i0 = j0 <;> simp [hij, Matrix.one_apply]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add,
          map_sub, map_mul] at h3
        rw [map_sub, map_one]; linear_combination h3
      rw [← ker_residueMap, RingHom.mem_ker]
      exact (mul_eq_zero.1 key).resolve_right (hu.map (rr A)).ne_zero
    · have hL' := (hb B f β r' hβ h).lift
      have hT2 := tw_tr f β hT (hφ i).2 h
      have he := tw_uniq hR hQ i hT2 hT'
      have := (hT2.ine τ hτ).symm.trans (hT'.ine τ hτ)
      rw [he] at this
      exact psi_eq (tw_ne hR hQ i hL' hT') this
    · obtain ⟨-, -, hpt⟩ := ptInt l E A y hR.fd
      obtain ⟨⟨σ, hσ⟩, hσL⟩ := hpt a (Gal L) ρb r hG.lift
      refine ⟨σ, hσ, ⟨hσL σ hσ, fun s hs hs' g hg => ?_, fun P hP hO hQP g hg => ?_⟩⟩
      · have := congrArg y (hG.pol s hs hs' g hg)
        rw [map_mul, map_pow, AlgHom.commutes] at this
        rw [← hσ _ (conj_mem hR.cm hs hs' hg), ← hσ _ ((Gal L).inv_mem hg)]
        exact (congrArg₂ _ rfl (tr_map _ _)).trans (this.trans (tr_map _ _).symm)
      · have : gen σ g = 1 := by rw [← hσ g hg.2]; simp [LocalLiftingRing.push, hG.unr P hP hO hQP g hg]
        exact map_inj (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective (by rw [map_one]; exact this)
  · have hU : ∀ i, ∀ g ∈ Ine (Q.P i) ⊓ Gal L, r g = 1 := fun i g hg =>
      hG.unr _ (hQ.max i) (hQ.out i) (fun j => j.elim0) g hg
    have htw : ∀ i, ∃ e, IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e 1 := fun i => by
      obtain ⟨e, he, hc, hred, hun⟩ := ex_e A (r (Q.φ i)).val (ρb (Q.φ i))
        (congrArg Units.val (red_eq hG.lift (hφ i).2)) (hQ.ss i) (Q.α i) (hQ.eig i)
      exact ⟨e, { idem := he
                  comm := fun g hg => (hc _ (comm_loc fd (hQ.max i) (hQ.frob i) hLF
                    (fun x hx => (hQ.split i hx).1) hG.lift (hU i) hg)).eq.symm
                  ine := fun g hg => by rw [hU i g hg]; simp
                  red := hred
                  unit := hun }⟩
    exact ⟨{ lift := hG.lift, pol := hG.pol,
             unr := fun P hP hO _ => hG.unr P hP hO (fun j => j.elim0),
             tw := fun i => let ⟨e, h⟩ := htw i; ⟨e, 1, h⟩ }, htw⟩
end LI
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
namespace LI
open _root_.PolarisedDeformation
export _root_.PolarisedDeformation (Pt)
namespace df1
open _root_.PolarisedDeformation.df1
export _root_.PolarisedDeformation.df1 (conj_mem)
variable {a : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l}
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
end LI
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
namespace LI
open _root_.PolarisedDeformation
export _root_.PolarisedDeformation (Pt TaylorWilesData₂)
namespace df1
open _root_.PolarisedDeformation.df1
variable {a : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l}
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
open _root_.PolarisedDeformation.df1 hiding constr key phi_loc tw_ne tw_uniq in
open _root_.RankTwoModularityLifting.LI.df1 in
theorem D.pts : D.Pts := fun l a _ E F L T ρb q N Q σ τ c hR hQ hσ hτ hTW => by
  obtain ⟨A, j, r, hj, hpt, hL, polarization_condition, hunr⟩ := constr hR hσ
  choose eA ψA hT hc using fun i => key hR hQ hj hpt hL i (hτ i) (hTW i)
  refine ⟨A, j, r, hj, ⟨hL, polarization_condition, hunr, fun i => ⟨eA i, ψA i, hT i⟩⟩, hpt, fun i e ψ hT' => ?_⟩
  have he := tw_uniq hR hQ i hT' (hT i)
  have := (hT'.ine (τ i) (hτ i)).symm.trans ((hT i).ine (τ i) (hτ i))
  rw [he] at this
  rw [psi_eq (tw_ne hR hQ i hL (hT i)) this, hc i]
end LI
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
namespace LI
open _root_.PolarisedDeformation
export _root_.PolarisedDeformation (V)
namespace df2
open _root_.PolarisedDeformation.df2
end df2
theorem df2.frm_of (hS : D.Schur) (hW : D.TWb) : D.Frm := by
  intro a T h₀ ha hh
  obtain ⟨P₀, Γ, ι, hΓn, hΓs, hι⟩ := df2.exGam a T h₀ ha hh
  refine ⟨Γ, ?_⟩
  intro l _ E F L ρb q N Q R r C j X hRes hQ hU hC
  let M : T → Matrix (Fin a) (Fin a) C.R :=
    fun P => 1 + Matrix.of fun i i' => ((Γ P i i').map X).getD 0
  have hM : ∀ P, (residue C.R).mapMatrix (M P) = 1 := by
    intro P; rw [← df2.mapOne]; intro i i'
    simp only [M, add_sub_cancel_left, Matrix.of_apply]
    cases h : Γ P i i' with
    | none => simp
    | some k => simpa using hC.mem k
  have hirr : Irr (Gal L) ρb := fun V hV => hRes.irr V fun h hh v hv => hV h hh.1 v hv
  have f1 : ∀ (A : CompleteNoetherianLocalAlgebra E) (f' : C.R →ₐ[OE E] A.R) (i i' : Fin a),
      f' ((1 : Matrix (Fin a) (Fin a) C.R) i i') = (1 : Matrix (Fin a) (Fin a) A.R) i i' := by
    intro A f' i i'; simp only [Matrix.one_apply]; split_ifs <;> simp
  refine ⟨fun P => df2.mkU (M P) (hM P), fun P i i' => by simp [M, df2.mkU_val], ?_⟩
  unfold IsFrm
  refine ⟨((hW l a E F L T ρb q N Q R r hRes hQ).1 hU.1).2.1 C j 1 (push j r)
    (fun i i' => by simp) (fun g _ => by simp [cj]),
    fun P => (df2.mapOne _).2 (by rw [df2.mkU_val]; exact hM P), ?_⟩
  intro A σ γ' hσ hγ'
  have hγ'' : ∀ P, (residue A.R).mapMatrix (γ' P).val = 1 := fun P => (df2.mapOne _).1 (hγ' P)
  obtain ⟨f₀, ⟨β₀, hβ₀, hf₀⟩, hu₀⟩ := hU.2 A σ hσ
  have hβ₀' : (residue A.R).mapMatrix β₀.val = 1 := (df2.mapOne _).1 hβ₀
  obtain ⟨u, hu_def⟩ : ∃ u, u = (γ' P₀ * β₀⁻¹).val ⟨0, ha⟩ ⟨0, ha⟩ := ⟨_, rfl⟩
  have hu : residue A.R u = 1 := by
    have h1 : (residue A.R).mapMatrix (γ' P₀ * β₀⁻¹).val = 1 := by
      rw [Units.val_mul, map_mul, hγ'' P₀, df2.one_inv β₀ hβ₀', one_mul]
    have := congrFun (congrFun h1 ⟨0, ha⟩) ⟨0, ha⟩
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply_eq] at this
    rw [hu_def]; exact this
  have hsc : (residue A.R).mapMatrix (Matrix.scalar (Fin a) u) = 1 := by
    ext i i'; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp [hu]
  obtain ⟨s, hsv⟩ : ∃ s : GL (Fin a) A.R, s.val = Matrix.scalar (Fin a) u :=
    ⟨df2.mkU _ hsc, df2.mkU_val _ _⟩
  have hsc' : ∀ x : GL (Fin a) A.R, s * x = x * s := fun x => Units.ext (by
    rw [Units.val_mul, Units.val_mul, hsv]
    exact (Matrix.scalar_commute u (fun _ => Commute.all _ _) _).eq)
  obtain ⟨β, hβ_def⟩ : ∃ β, β = s * β₀ := ⟨_, rfl⟩
  have hβ' : (residue A.R).mapMatrix β.val = 1 := by
    rw [hβ_def, Units.val_mul, map_mul, hsv, hsc, hβ₀', one_mul]
  have hcj : ∀ g, cj β σ g = cj β₀ σ g := by
    intro g; simp only [cj, hβ_def, mul_inv_rev]
    calc s * β₀ * σ g * (β₀⁻¹ * s⁻¹) = s * (β₀ * σ g * β₀⁻¹) * s⁻¹ := by group
      _ = (β₀ * σ g * β₀⁻¹) * s * s⁻¹ := by rw [hsc']
      _ = β₀ * σ g * β₀⁻¹ := by group
  let b : Fin h₀ → A.R := fun k => ((γ' (ι k).1 * β⁻¹).val - 1) (ι k).2.1 (ι k).2.2
  have hb : ∀ k, b k ∈ maximalIdeal A.R := fun k => (df2.mapOne _).2 (by
    rw [Units.val_mul, map_mul, hγ'', df2.one_inv β hβ', one_mul]) _ _
  have hoo : (γ' P₀ * β⁻¹).val ⟨0, ha⟩ ⟨0, ha⟩ = 1 := by
    have h1 : (γ' P₀ * β⁻¹).val * s.val = (γ' P₀ * β₀⁻¹).val := by
      rw [← Units.val_mul]; congr 1; rw [hβ_def, mul_inv_rev]; group
    have h2 := congrFun (congrFun h1 ⟨0, ha⟩) ⟨0, ha⟩
    rw [hsv, Matrix.scalar_apply, Matrix.mul_diagonal, ← hu_def] at h2
    have hu' : IsUnit u := (residue_ne_zero_iff_isUnit u).1 (by rw [hu]; exact one_ne_zero)
    exact hu'.mul_right_cancel (h2.trans (one_mul u).symm)
  have hfr : ∀ (f' : C.R →ₐ[OE E] A.R) (β' : GL (Fin a) A.R),
      (∀ k, f' (X k) = ((γ' (ι k).1 * β'⁻¹).val - 1) (ι k).2.1 (ι k).2.2) →
      (γ' P₀ * β'⁻¹).val ⟨0, ha⟩ ⟨0, ha⟩ = 1 → ∀ P,
      Matrix.GeneralLinearGroup.map (f' : C.R →+* A.R) (df2.mkU (M P) (hM P)) = γ' P * β'⁻¹ := by
    intro f' β' hk hoo' P
    refine Matrix.GeneralLinearGroup.ext fun i i' => ?_
    rw [Matrix.GeneralLinearGroup.map_apply, df2.mkU_val]
    simp only [M, Matrix.add_apply, Matrix.of_apply, map_add, RingHom.coe_coe, f1]
    cases h : Γ P i i' with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := (hΓn P i i').1 h
      simp [hoo']
    | some k =>
      have := hΓs P i i' k h
      simp only [Option.map_some, Option.getD_some, hk k, this, Matrix.sub_apply]
      ring
  obtain ⟨f, ⟨hf1, hf2⟩, hfu⟩ := hC.up A (fun _ => f₀) b hb
  have hfj : ((f : C.R →+* A.R).comp (j : R.R →+* C.R)) = (f₀ : R.R →+* A.R) :=
    RingHom.ext fun x => AlgHom.ext_iff.1 (hf1 ()) x
  refine ⟨f, ⟨β, (df2.mapOne _).2 hβ', fun g hg => ?_, hfr f β hf2 hoo⟩, ?_⟩
  · rw [df2.push_push, hfj, hcj, hf₀ g hg]
  rintro f' ⟨β', hβ'1, hp', hfr'⟩
  have hf'j : f'.comp j = f₀ := hu₀ _ ⟨β', hβ'1,
    fun g hg => by rw [← hp' g hg, df2.push_push, AlgHom.comp_toRingHom]⟩
  have hcomm : ∀ g ∈ Gal L, (β₀⁻¹ * β').val * (σ g).val = (σ g).val * (β₀⁻¹ * β').val := by
    intro g hg
    have e1 : cj β' σ g = cj β₀ σ g := by
      rw [← hp' g hg, ← hf₀ g hg, df2.push_push, ← hf'j, AlgHom.comp_toRingHom]
    simp only [cj] at e1
    rw [← Units.val_mul, ← Units.val_mul]; congr 1
    calc β₀⁻¹ * β' * σ g = β₀⁻¹ * (β' * σ g * β'⁻¹) * β' := by group
      _ = β₀⁻¹ * (β₀ * σ g * β₀⁻¹) * β' := by rw [e1]
      _ = σ g * (β₀⁻¹ * β') := by group
  obtain ⟨c, hc⟩ := (hS l a E (Gal L) ρb A σ hRes.fd ha hirr hσ.lift).1 _ hcomm
  have hβ'v : β'.val = β₀.val * Matrix.scalar (Fin a) c := by
    rw [← hc, ← Units.val_mul, mul_inv_cancel_left]
  have hoo' : (γ' P₀ * β'⁻¹).val ⟨0, ha⟩ ⟨0, ha⟩ = 1 := by
    have := congrArg (fun g : GL (Fin a) A.R => (g : Matrix (Fin a) (Fin a) A.R) ⟨0, ha⟩ ⟨0, ha⟩)
      (hfr' P₀)
    simp only at this
    rw [Matrix.GeneralLinearGroup.map_apply, df2.mkU_val] at this
    simp only [M, Matrix.add_apply, Matrix.of_apply, (hΓn P₀ _ _).2 ⟨rfl, rfl, rfl⟩, Option.map_none,
      Option.getD_none, add_zero, Matrix.one_apply_eq, map_one] at this
    exact this.symm
  have huc : u = c := by
    have h1 : (γ' P₀ * β₀⁻¹).val = (γ' P₀ * β'⁻¹).val * Matrix.scalar (Fin a) c := by
      have : (β' * β₀⁻¹).val = Matrix.scalar (Fin a) c := by
        rw [Units.val_mul, hβ'v, ← (Matrix.scalar_commute c (fun _ => Commute.all _ _) β₀.val).eq,
          Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      rw [← this, ← Units.val_mul]; congr 1; group
    rw [hu_def, h1, Matrix.scalar_apply, Matrix.mul_diagonal, hoo', one_mul]
  have hββ : β' = β := Units.ext (by
    rw [hβ'v, hβ_def, Units.val_mul, hsv, huc,
      ← (Matrix.scalar_commute c (fun _ => Commute.all _ _) β₀.val).eq])
  subst hββ
  refine hfu f' ⟨fun _ => hf'j, fun k => ?_⟩
  have := congrArg (fun g : GL (Fin a) A.R => (g : Matrix (Fin a) (Fin a) A.R) (ι k).2.1 (ι k).2.2)
    (hfr' (ι k).1)
  simp only at this
  rw [Matrix.GeneralLinearGroup.map_apply, df2.mkU_val] at this
  simp only [M, Matrix.add_apply, Matrix.of_apply, hι k, Option.map_some, Option.getD_some, map_add,
    RingHom.coe_coe, f1] at this
  simp only [b, Matrix.sub_apply]; rw [← this]; ring
theorem D.frm : D.Frm := df2.frm_of D.schur D.tWb
end LI
end
section
open scoped Matrix Pointwise
open _root_.PolarisedDeformation.df1 hiding constr key phi_loc tw_ne tw_uniq
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing _root_.RankTwoModularityLifting.LI.df1
namespace LI.df2
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df2
export _root_.PolarisedDeformation (TaylorWilesData₂)
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}
theorem glift_congr (hW : D.TWb) {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q N : ℕ}
    {Q : TaylorWilesData₂ E q} (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {A : CompleteNoetherianLocalAlgebra E} {r r' : Rep a A.R}
    (h : PolarisedTaylorWilesLift F L T ρb Q A r) (e : ∀ g ∈ Gal L, r g = r' g) : PolarisedTaylorWilesLift F L T ρb Q A r' :=
  ((hW l a E F L T ρb q N Q A r hR hQ).1 h).2.1 A (AlgHom.id _ _) 1 r' (fun i j => by simp)
    (fun g hg => by simp [cj, push, e g hg])
end LI.df2
end
section
open scoped Matrix Pointwise
open _root_.PolarisedDeformation.df1 hiding constr key phi_loc tw_ne tw_uniq
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing _root_.RankTwoModularityLifting.LI.df1
namespace LI.df2
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df2
export _root_.PolarisedDeformation (TaylorWilesData₂)
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}
theorem framed (hW : D.TWb) {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q N : ℕ}
    (Q : TaylorWilesData₂ E q) (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) :
    ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep a R.R), PolarisedTaylorWilesLift F L T ρb Q R ρ ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep a A.R),
      PolarisedTaylorWilesLift F L T ρb Q A σ → ∃! f : R.R →ₐ[OE E] A.R, ∀ g ∈ Gal L,
        push (f : R.R →+* A.R) ρ g = σ g := by
  obtain ⟨B, hB⟩ := exists_finset_off_imp_out_and_not_same F T hR.reps.1 Q.P hQ.max
  let Z : Set G := {g | ∃ P : Ideal Zb, P.IsMaximal ∧ GreenbergWilesCohomology.Out F T P ∧ (∀ i, ¬ Same F (Q.P i) P) ∧
    g ∈ Ine P ⊓ Gal L}
  obtain ⟨R₀, ρ₀, hU⟩ := univExZ hR.fd (Gal L) Z (fun g ⟨_, _, _, _, hg⟩ => hg.2) ρb hR.ovr
    (fun g ⟨P, hP, hO, _, hg⟩ => hR.unr P hP hO (fun i => Fin.elim0 i) g hg)
    (fun N' fN' => by
      obtain ⟨Γ, h1, h2⟩ := mazur_condition_of_trivial_on_inertia (Fact.out : l.Prime) L hR.cm.fd B N' fN'
      exact ⟨Γ, h1, fun Q' _ f hf hs hz hp => h2 Q' f hf hs
        (fun P hP hB' g hg => hz g ⟨P, hP, (hB P hB').1, (hB P hB').2, hg⟩) hp⟩)
  have hphi : ∀ i, Q.φ i ∈ loc L (Q.P i) := fun i => by
    have h1 := LocalLiftingRing.B.frob_loc hR.cm.tr.1 (hQ.max i) (hQ.frob i)
    exact ⟨h1.1, (hQ.split i h1).1⟩
  have hred : ∀ g ∈ Gal L, (rr R₀).mapMatrix (ρ₀ g).val = (ρb g).val := fun g hg =>
    congrArg Units.val ((red_iff R₀ _ _).1 (hU.1.1.red g hg))
  choose e he1 he2 he3 he4 using fun i => ex_e R₀ (ρ₀ (Q.φ i)).val (ρb (Q.φ i))
    (hred _ (hphi i).2) (hQ.ss i) (Q.α i) (hQ.eig i)
  choose pp qq hpq using fun i => ne_e R₀ (ρ₀ (Q.φ i)).val (e i) (ρb (Q.φ i)) (hred _ (hphi i).2)
    (Q.α i) (hQ.eig i) (he4 i)
  let cc : Fin q → R₀.R := fun i => ((hpq i).unit⁻¹ : R₀.Rˣ)
  have D : TaylorWilesRelationData F L T ρb Q R₀ ρ₀ e pp qq cc := ⟨hU.1.1, fun P hP hO hS g hg => hU.1.2 g ⟨P, hP, hO, hS, hg⟩,
    he1, fun i => (he2 i _ (Commute.refl _)).symm, he3, he4, fun i => (hpq i).val_inv_mul, hphi⟩
  have hI : Ideal.span (Gens F L Q ρ₀ e pp qq cc) ≤ maximalIdeal R₀.R := by
    rw [Ideal.span_le]
    intro x hx
    let R₁ := quotientCompleteLocal R₀ (maximalIdeal R₀.R) le_rfl
    let π₁ : R₀.R →ₐ[OE E] R₁.R := Ideal.Quotient.mkₐ (OE E) _
    have hinj : Function.Injective (rr R₁) := by
      rw [injective_iff_map_eq_zero]; intro y hy
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      have : rr R₀ z = 0 := (residueMap_algHom₂ π₁ z).symm.trans hy
      rw [← RingHom.mem_ker, ker_residueMap] at this
      exact Ideal.Quotient.eq_zero_iff_mem.2 this
    have hinjM : ∀ M M' : Matrix (Fin a) (Fin a) R₁.R, (rr R₁).mapMatrix M = (rr R₁).mapMatrix M' →
        M = M' := fun M M' h => by
      ext i j; exact hinj (congrFun (congrFun h i) j)
    have hrr : ∀ g ∈ Gal L, (rr R₁).mapMatrix (push (π₁ : R₀.R →+* R₁.R) ρ₀ g).val = (ρb g).val :=
      fun g hg => by
        rw [← hred g hg]; ext i j; exact residueMap_algHom₂ π₁ _
    have hLF : Gal L ≤ Gal F := Gal_anti hR.cm.le
    have hnil : PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) R₁ (push (π₁ : R₀.R →+* R₁.R) ρ₀) := by
      refine ⟨lift_push hU.1.1 π₁ (fun r hr => map_max π₁ hr), fun s hs hsL g hg => hinj ?_,
        fun P hP hO _ g hg => Units.ext (hinjM _ _ ?_), fun i => Fin.elim0 i⟩
      · have hsg : s * g * s⁻¹ ∈ Gal L := hR.cm.two _ (mul_mem hs (hLF hg)) _ (inv_mem hs)
          (fun h => hsL (by simpa using mul_mem h (inv_mem hg))) (fun h => hsL (by simpa using inv_mem h))
        rw [map_mul, map_pow, residueMap_algebraMap₃, rr_trace₂, rr_trace₂, hrr _ hsg, hrr _ (inv_mem hg)]
        exact hR.pol s hs hsL g hg
      · rw [hrr g hg.2, hR.unr P hP hO (fun i => Fin.elim0 i) g hg]; simp
    have h1 := ((hW l a E F L T ρb q N Q R₁ _ hR hQ).2 hnil).1
    exact Ideal.Quotient.eq_zero_iff_mem.1 (D.gens_of R₁ π₁ h1 x hx)
  let R := quotientCompleteLocal R₀ _ hI
  let π : R₀.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) _
  refine ⟨R, push (π : R₀.R →+* R.R) ρ₀, D.gl_of R π fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hx), fun A σ hσ => ?_⟩
  obtain ⟨f₀, hf₀, hu⟩ := hU.2 A σ hσ.lift fun g ⟨P, hP, hO, hS, hg⟩ => hσ.unr P hP hO hS g hg
  have hg0 : PolarisedTaylorWilesLift F L T ρb Q A (push (f₀ : R₀.R →+* A.R) ρ₀) :=
    glift_congr hW hR hQ hσ fun g hg => (hf₀ g hg).symm
  have hk : Ideal.span (Gens F L Q ρ₀ e pp qq cc) ≤ RingHom.ker f₀ := by
    rw [Ideal.span_le]; intro x hx; exact D.gens_of A f₀ hg0 x hx
  refine ⟨Ideal.Quotient.liftₐ _ f₀ hk, fun g hg => ?_, fun f' hf' => ?_⟩
  · rw [LocalLiftingRing.push_push, ← hf₀ g hg]; rfl
  · refine Ideal.Quotient.algHom_ext _ (hu (f'.comp π) fun g hg => ?_)
    rw [← hf' g hg, LocalLiftingRing.push_push, AlgHom.comp_toRingHom]
end LI.df2
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix
open _root_.PolarisedDeformation.df1 hiding constr key phi_loc tw_ne tw_uniq
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing _root_.RankTwoModularityLifting.LI.df1
namespace LI.df2
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df2
export _root_.PolarisedDeformation (One TaylorWilesData₂ V)
export _root_.PolarisedDeformation.df2 (Phi bar_one inj_of_basis step)
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}
theorem univEx' (hW : D.TWb) {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q N : ℕ}
    (Q : TaylorWilesData₂ E q) (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) : ∃ R r, IsUnivG F L T ρb Q R r := by
  obtain ⟨R₀, ρ₀, hGL, hU⟩ := framed hW Q hR hQ
  have ha : 0 < a := hR.pos
  have hirr : Irr (Gal L) ρb := fun V hV => hR.irr V fun h hh v hv => hV h hh.1 v hv
  obtain ⟨gs, hgs, hB⟩ := bas_b ha hR.ovr.1 hirr
  obtain ⟨cO, w, hcO, hw0, hw⟩ := exW (E := E) ha (fun p => (ρb (gs p)).val)
    (fun p i j => hR.ovr.2.2 _ (hgs p) i j) (fun D hD h0 => inj_of_basis ha _ hB D hD h0)
  have hnear : ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep a A.R), IsLift E (Gal L) ρb (maximalIdeal A.R) σ → ∀ p,
      EntriesMemIdeal₂ (maximalIdeal A.R) ((σ (gs p)).val - (algebraMap (OE E) A.R).mapMatrix (cO p)) := by
    intro A σ hσ p
    rw [MI_maximalIdeal_iff_mapMatrix_eq_zero, map_sub]
    have h1 := congrArg Units.val (red_eq hσ (hgs p))
    have h2 : (rr A).mapMatrix ((algebraMap (OE E) A.R).mapMatrix (cO p)) = (ρb (gs p)).val := by
      rw [← hcO p]; ext i j; simp [residueMap_algebraMap₃]
    rw [h2, sub_eq_zero]; exact h1
  have hWl := fun (A B : CompleteNoetherianLocalAlgebra E) r (h : PolarisedTaylorWilesLift F L T ρb Q A r) =>
    ((hW l a E F L T ρb q N Q A r hR hQ).1 h).2.1 B
  set J := Ideal.span (Set.range fun ij : Fin a × Fin a => Phi w cO gs ρ₀ ij.1 ij.2)
  have hJ : J ≤ maximalIdeal R₀.R := by
    rw [Ideal.span_le]; rintro _ ⟨ij, rfl⟩
    exact MI_Wl_of_forall _ (hnear R₀ ρ₀ hGL.lift) ij.1 ij.2
  let R := quotientCompleteLocal R₀ J hJ
  let π : R₀.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) J
  have hπΦ : Phi w cO gs (push (π : R₀.R →+* R.R) ρ₀) = 0 := by
    ext i j; rw [← phi_map]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨(i, j), rfl⟩)
  refine ⟨R, push (π : R₀.R →+* R.R) ρ₀,
    hWl R₀ R ρ₀ hGL π 1 _ (fun i j => by simp) (fun g _ => by simp [cj]), fun A σ hσ => ?_⟩
  obtain ⟨β, hβ, hΦβ⟩ := norm_ex A ha hw hw0 σ (hnear A σ hσ.lift)
  have hβi : One A β⁻¹ := (MI_maximalIdeal_iff_mapMatrix_eq_zero A).2 (by rw [map_sub, (bar_one A hβ).2, map_one, sub_self])
  have hσ' : PolarisedTaylorWilesLift F L T ρb Q A (cj β σ) := hWl A A σ hσ (AlgHom.id _ _) β⁻¹ (cj β σ) hβi
    (fun g _ => by
      rw [show cj β⁻¹ (cj β σ) g = σ g by simp only [cj]; group]
      simp [push])
  obtain ⟨f₀, hf₀, hu₀⟩ := hU A (cj β σ) hσ'
  have hk : J ≤ RingHom.ker f₀ := by
    rw [Ideal.span_le]; rintro _ ⟨ij, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, phi_map, phi_congr (fun p => hf₀ _ (hgs p)), hΦβ]; rfl
  refine ⟨Ideal.Quotient.liftₐ J f₀ hk, ⟨β, hβ, fun g hg => ?_⟩, fun f' ⟨β', hβ', hf'⟩ => ?_⟩
  · rw [LocalLiftingRing.push_push, ← hf₀ g hg]; rfl
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = β' * β⁻¹ := ⟨_, rfl⟩
  have hY : One A Y := (MI_maximalIdeal_iff_mapMatrix_eq_zero A).2 (by
    rw [hYd, map_sub, Units.val_mul, map_mul, (bar_one A hβ').1, (bar_one A hβ).2, mul_one, map_one, sub_self])
  have e1 : cj β' σ = cj Y (cj β σ) := by funext g; simp only [hYd, cj]; group
  have hΦY : Phi w cO gs (cj Y (cj β σ)) = 0 := by
    rw [← e1, ← phi_congr (fun p => hf' _ (hgs p))]
    ext i j
    rw [← phi_map, hπΦ]; simp
  obtain ⟨c, hc⟩ := norm_uniq A ha hw (cj β σ) (fun p => cj_sub_mem_maximalIdeal A hβ (hnear A σ hσ.lift p)) hΦβ Y hY hΦY
  have descentField1 : ∀ x : GL (Fin a) A.R, Y * x = x * Y := fun x => Units.ext (by
    rw [Units.val_mul, Units.val_mul, hc]
    exact (Matrix.scalar_commute c (fun _ => Commute.all _ _) _).eq)
  have e2 : ∀ g, cj β' σ g = cj β σ g := fun g => by
    rw [e1]; simp only [cj] at *
    calc Y * (β * σ g * β⁻¹) * Y⁻¹ = (β * σ g * β⁻¹) * Y * Y⁻¹ := by rw [descentField1]
      _ = β * σ g * β⁻¹ := by group
  have h3 : f'.comp π = f₀ := hu₀ _ fun g hg => by
    rw [AlgHom.comp_toRingHom, ← LocalLiftingRing.push_push, hf' g hg, e2]
  exact Ideal.Quotient.algHom_ext _ (h3.trans (Ideal.Quotient.liftₐ_comp J f₀ hk).symm)
end LI.df2
end
section
open scoped Matrix
open _root_.PolarisedDeformation.df1 hiding constr key phi_loc tw_ne tw_uniq
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing _root_.RankTwoModularityLifting.LI.df1
namespace LI.df2
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df2
export _root_.PolarisedDeformation (One TaylorWilesData₂ V)
export _root_.PolarisedDeformation.df2 (bar_one step tr_push)
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}
theorem maximalIdeal_le_span_traces_sup_sq₂ (hW : D.TWb) {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q N : ℕ}
    {Q : TaylorWilesData₂ E q} (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {R : CompleteNoetherianLocalAlgebra E} {r : Rep a R.R}
    (hU : IsUnivG F L T ρb Q R r) :
    maximalIdeal R.R ≤ Ideal.span {u | u ∈ Algebra.adjoin (OE E)
      {t : R.R | ∃ g ∈ Gal L, t = (r g).val.trace} ∧ u ∈ maximalIdeal R.R} ⊔ maximalIdeal R.R ^ 2 := by
  set S₀ := Algebra.adjoin (OE E) {t : R.R | ∃ g ∈ Gal L, t = (r g).val.trace}
  set K := Ideal.span {u | u ∈ S₀ ∧ u ∈ maximalIdeal R.R} ⊔ maximalIdeal R.R ^ 2
  have hK : K ≤ maximalIdeal R.R :=
    sup_le (Ideal.span_le.2 fun u hu => hu.2) (Ideal.pow_le_self two_ne_zero)
  let B := quotientCompleteLocal R K hK
  let π : R.R →ₐ[OE E] B.R := Ideal.Quotient.mkₐ (OE E) K
  have hπ : ∀ u ∈ S₀, u ∈ maximalIdeal R.R → π u = 0 := fun u h1 h2 =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨h1, h2⟩))
  obtain ⟨fc, hfc⟩ := exConst R B.R fun o ho => by
    have := hπ (algebraMap _ _ o) (Subalgebra.algebraMap_mem _ _) (R.lam o ho)
    rwa [AlgHom.commutes] at this
  have hWl := fun (A' : CompleteNoetherianLocalAlgebra E) r (h : PolarisedTaylorWilesLift F L T ρb Q A' r) =>
    ((hW l a E F L T ρb q N Q A' r hR hQ).1 h).2.1 B
  have hGπ : PolarisedTaylorWilesLift F L T ρb Q B (push (π : R.R →+* B.R) r) :=
    hWl R r hU.1 π 1 _ (fun i j => by simp) (fun g _ => by simp [cj])
  have hGc : PolarisedTaylorWilesLift F L T ρb Q B (push (fc : R.R →+* B.R) r) :=
    hWl R r hU.1 fc 1 _ (fun i j => by simp) (fun g _ => by simp [cj])
  have htr : ∀ g ∈ Gal L, (push (π : R.R →+* B.R) r g).val.trace =
      (push (fc : R.R →+* B.R) r g).val.trace := by
    intro g hg
    rw [tr_push, tr_push]
    obtain ⟨o, ho⟩ := R.res (r g).val.trace
    have h1 : (r g).val.trace - algebraMap _ _ o ∈ S₀ :=
      sub_mem (Algebra.subset_adjoin ⟨g, hg, rfl⟩) (Subalgebra.algebraMap_mem _ _)
    have e1 := hπ _ h1 ho
    have e2 := hfc _ ho
    rw [map_sub, sub_eq_zero, AlgHom.commutes] at e1 e2
    simp only [RingHom.coe_coe]; rw [e1, e2]
  have hirr : Irr (Gal L) ρb := fun V hV => hR.irr V fun h hh v hv => hV h hh.1 v hv
  obtain ⟨-, -, h3⟩ := D.schur l a E (Gal L) ρb B (push (fc : R.R →+* B.R) r) hR.fd hR.pos hirr
    hGc.lift
  obtain ⟨β, hβ, hβr⟩ := h3 _ hGπ.lift htr
  have hβi : One B β⁻¹ := (MI_maximalIdeal_iff_mapMatrix_eq_zero B).2 (by rw [map_sub, (bar_one B hβ).2, map_one, sub_self])
  obtain ⟨f, -, hfu⟩ := hU.2 B _ hGπ
  have e1 : π = f := hfu π ⟨1, fun i j => by simp, fun g _ => by simp [cj]⟩
  have e2 : fc = f := hfu fc ⟨β⁻¹, hβi, fun g hg => by
    simp only [cj]; rw [hβr g hg]; simp only [cj]; group⟩
  intro x hx
  have : π x = 0 := by rw [e1, ← e2]; exact hfc x hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 this
end LI.df2
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
namespace LI.df2
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df2
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
end LI.df2
theorem LI.D.univ : D.Univ := fun _ _ _ _ _ _ _ _ _ _ Q hR hQ =>
  ⟨df2.univEx' D.tWb Q hR hQ, fun R r hU x n => _root_.PolarisedDeformation.df2.approx R _ (df2.maximalIdeal_le_span_traces_sup_sq₂ D.tWb hR hQ hU) x n⟩
end
end RankTwoModularityLifting
end
