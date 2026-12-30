import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.ResidualData
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.ExtendingHomomorphisms
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.TaylorWilesPlaces
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TrivSqZeroExt

namespace RankTwoModularityLifting.LI.df4
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {T : Finset (Ideal Zb)} {D : Ad E F L ρb} {q N : ℕ} {Q : TaylorWilesData₂ E q}
  {e : Ideal Zb → Matrix (Fin a) (Fin a) D.k}

theorem triv_mem (hR : Res F L T E ρb) (hs : GreenbergWilesCohomology.Setup l F D.k _ _ D.ad D.ad' D.B T)
    (hQ : Q.Ok F L T ρb N) (β y) : triv D T β y ∈ FramedCocycleSubspace F D.ad T Q.set e := by
  have h0 : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → ∀ g : Gal F, g.1 ∈ Ine P →
      (triv D T β y).1 g = 0 := fun P hP ho g hg => by
    simp [triv, hs.unr P hP ho g ⟨hg, g.2⟩, hR.cm.unr P hP ⟨hg, g.2⟩]
  refine ⟨⟨fun g h => ?_, ?_⟩, fun P g hg => by simp [triv, hR.split P P.2 ⟨hg, g.2⟩],
    fun P hP ho _ => h0 P hP ho, fun P hP g hg => ⟨0, ?_⟩⟩
  · simp only [triv, Subgroup.coe_mul, hs.hom g g.2 h h.2, LinearEquiv.mul_apply, map_add, map_sub]
    by_cases e : g.1 ∈ Gal L <;> by_cases e' : h.1 ∈ Gal L
    · simp [e, e', mul_mem e e']
    · simp [e, e', mul_mem_cancel_left e, ad_one e]; abel
    · simp [e, e', mul_mem_cancel_right e']; abel
    · simp [e, e', hR.cm.two _ g.2 _ h.2 e e', ad_one' g.2 e]; abel
  · obtain ⟨K, fK, hK⟩ := hs.sm
    have := hR.cm.fd
    exact ⟨K ⊔ L, inferInstance, fun g hg => by
      simp [triv, hK g g.2 (Gal_anti le_sup_left hg), Gal_anti le_sup_right hg]⟩
  · obtain ⟨i, rfl⟩ := mem_set.1 hP
    rw [h0 _ (hQ.max i) (hQ.out i) g hg, zero_smul]

variable [Finite D.k]
theorem toZ (hS : _root_.PolarisedDeformation.D.Schur) (hW : RankTwoModularityLifting.LI.D.TWb) (hA : IsHom (Gal F) D.ad) (hR : Res F L T E ρb)
    (hQ : Q.Ok F L T ρb N) (he : D.Prj Q e) {r γ} (hr : PolarisedTaylorWilesLift F L T ρb Q (DualNumberObject D) r)
    (hγ : ∀ P, One _ (γ P)) (hl : ∀ P : T, ∀ g ∈ loc L P.1, cj (γ P) r g = ρ0 D g) :
    ∃ z ∈ FramedCocycleSubspace F D.ad T Q.set e, RepresentsFramedLift z r γ := by
  obtain ⟨c, hZ, hL⟩ := exists_cocycle_extending_deformation hS hR hA hr.lift hr.pol
  choose α hα using fun P => I0_ex D (hγ P)
  have hu : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → ∀ g : Gal F, g.1 ∈ Ine P →
      r g = I0 D (c g) := fun P hP ho g hg => by
    have h := hR.cm.unr P hP ⟨hg, g.2⟩
    rw [hL g h, ρ0, push, ρ_unr hR hP ho ⟨hg, h⟩, map_one, mul_one]
  refine ⟨(c, α), ⟨hZ, fun P g hg => ?_, fun P hP ho hq g hg => ?_, fun P hP g hg => ?_⟩, hL, hα⟩
  · have h := hR.split P P.2 ⟨hg, g.2⟩
    exact (loc_iff h (hL g h)).1 (hα P ▸ hl P g ⟨hg, h⟩)
  · refine I0_inj D ?_
    rw [I0_zero, ← hu P hP ho g hg]
    exact hr.unr P hP ho (fun i => hq _ (mem_set.2 ⟨i, rfl⟩)) g ⟨hg, hR.cm.unr P hP ⟨hg, g.2⟩⟩
  · obtain ⟨i, rfl⟩ := mem_set.1 hP
    obtain ⟨ε, ψ, w⟩ := hr.tw i
    have hg' : g.1 ∈ Ine (Q.P i) ⊓ Gal L := ⟨hg, hR.cm.unr _ (hQ.max i) ⟨hg, g.2⟩⟩
    obtain ⟨t, ht⟩ := (S0_ker D _).1 ((res_zero D).2
      (((hW l a E F L T ρb q N Q _ r hR hQ).1 hr).1 i ε ψ w g hg').1)
    obtain ⟨α₀, h1, h2⟩ := he i
    have := hR.cm.tr.1; have := nf F; have := hQ.max i
    have hφ : Q.φ i ∈ loc L (Q.P i) :=
      ⟨frob_Dec (hQ.frob i), (hQ.split i ⟨frob_Dec (hQ.frob i), (hQ.frob i).1⟩).1⟩
    let π := (res D (DualNumberObject D)).mapMatrix (m := Fin a)
    have p1 : π (r (Q.φ i)).val = (D.ρ (Q.φ i)).val :=
      congrArg Units.val (lift_red D le_rfl hr.lift hφ.2)
    have p2 : π (algebraMap _ _ (Q.α i)) = α₀ • 1 := by
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← algebraMap_smul D.k,
        D.ι.injective ((ι_alg D _).trans h1.symm)]
    have e1 : π ε = e (Q.P i) := proj_eq h2 (by rw [← map_mul, w.idem])
      (by rw [← p1, ← map_mul, ← map_mul, w.comm _ hφ])
      (by rw [← p1, ← p2, ← map_sub, ← map_mul]; ext i j; exact (res_zero D).2 (w.red i j))
      (by simpa only [map_add, map_mul, map_sub, map_one, p1, p2] using w.unit.map π)
    refine ⟨t (), I0_inj D (Units.ext ?_)⟩
    rw [← hu _ (hQ.max i) (hQ.out i) g hg, w.ine g hg', ← e1, I0, SquareZeroExtension₄.I_val, sub_add,
      sub_eq_add_neg, neg_sub, add_right_inj]
    ext i j
    rw [SquareZeroExtension₄.KM_apply_eq_kappa, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← sub_one_mul, ← ht, mul_comm,
      (S0 D).mul]
    exact congrArg _ (funext fun _ => mul_comm _ _)

theorem u_loc (hR : Res F L T E ρb) {A : CompleteNoetherianLocalAlgebra E} {ρv : Rep a A.R} {H} (hH : H ≤ Gal L)
    (h : IsUniv E H ρb A ρv) (u : A.R →ₐ[OE E] (DualNumberObject D).R) :
    (∀ m, snd (u m) = 0) ↔ ∀ g ∈ H, push (u : A.R →+* (DualNumberObject D).R) ρv g = ρ0 D g := by
  have h0 : ∀ g ∈ H, push ((il D).comp (res D A) : A.R →+* (DualNumberObject D).R) ρv g = ρ0 D g := fun g hg => by
    rw [ρ0, push, push, ← lift_red D hH h.1 hg]; rfl
  constructor
  · intro h1
    have : u = (il D).comp (res D A) := AlgHom.ext fun m =>
      TrivSqZeroExt.ext ((res_dualNumberObject D _).symm.trans (res_map D u m)) (h1 m)
    rwa [this]
  · intro h1 m
    rw [(h.2 (DualNumberObject D) (ρ0 D) (lift_push (K_lift D hR hH) (il D)
      fun x hx => map_max (R := ResidueFieldObject D) (il D) hx)).unique h1 h0]; rfl

theorem frm_one (D : Ad E F L ρb) {q} {Q : TaylorWilesData₂ E q} {C : CompleteNoetherianLocalAlgebra E} {r γ} (hF : IsFrm F L T ρb Q C r γ) (hW : RankTwoModularityLifting.LI.D.TWb)
    (hR : Res F L T E ρb) {N} (hQ : Q.Ok F L T ρb N) {A : CompleteNoetherianLocalAlgebra E} (u : C.R →ₐ[OE E] A.R) :
    PolarisedTaylorWilesLift F L T ρb Q A (push (u : C.R →+* A.R) r) ∧ ∀ P, One A (gm (u : C.R →+* A.R) (γ P)) :=
  ⟨((hW l a E F L T ρb q N Q C r hR hQ).1 hF.1).2.1 A u 1 _ ((one_iff D).2 (map_one _))
    fun g _ => by simp [cj],
   fun P => (one_iff D).2 (by rw [rg_gm_algHom D u, (one_iff D).1 (hF.2.1 P)])⟩

theorem count1 (hS : _root_.PolarisedDeformation.D.Schur) (hW : RankTwoModularityLifting.LI.D.TWb) (hR : Res F L T E ρb)
    (hs : GreenbergWilesCohomology.Setup l F D.k _ _ D.ad D.ad' D.B T) {q N : ℕ} {Q : TaylorWilesData₂ E q} {e} (hQ : Q.Ok F L T ρb N)
    (he : D.Prj Q e) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv C r γ f} (hL : AreUniversalLocalLifts L ρb Rv ρv)
    (hF : IsFrm F L T ρb Q C r γ) (hC : Cls L ρv r γ f) [Finite (FramedCocycleSubspace F D.ad T Q.set e)] :
    Nat.card (U D f) * Nat.card (Matrix (Fin a) (Fin a) D.k) * Nat.card D.k ≤
      Nat.card (FramedCocycleSubspace F D.ad T Q.set e) := by
  have loc : ∀ u : U D f, ∀ P : T, ∀ g ∈ loc L P.1,
      cj (gm (u.1 : C.R →+* (DualNumberObject D).R) (γ P)) (push (u.1 : C.R →+* (DualNumberObject D).R) r) g = ρ0 D g :=
    fun u P g hg => by
      rw [← push_cls hC u.1 P g hg]
      exact (u_loc hR inf_le_right (hL P) (u.1.comp (f P))).1 (u.2 P) g hg
  choose z hz hr using fun u : U D f => toZ hS hW hs.hom hR hQ he (frm_one D hF hW hR hQ u.1).1
    (frm_one D hF hW hR hQ u.1).2 (loc u)
  let Φ : U D f × Matrix (Fin a) (Fin a) D.k × D.k → FramedCocycleSubspace F D.ad T Q.set e :=
    fun p => ⟨z p.1, hz p.1⟩ + ⟨triv D T p.2.1 p.2.2, triv_mem hR hs hQ _ _⟩
  rw [← Nat.card_prod, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun p => Φ ⟨p.1.1, p.1.2, p.2⟩) fun ⟨⟨u, β⟩, y⟩ ⟨⟨u', β'⟩, y'⟩ h => ?_
  have h0 : z u + triv D T β y = z u' + triv D T β' y' := congrArg Subtype.val h
  obtain ⟨c, hc, hc', -⟩ := conj_ex hR.cm
  have ha := hR.pos
  have hu : u = u' := by
    obtain ⟨h1, h2⟩ := representsFramedLift_conj (hr u) (hr u') (β - β') (fun g hg => by
      have := congrFun (congrArg Prod.fst h0) g
      simp only [Prod.fst_add, Pi.add_apply, triv, hg, if_true, add_zero] at this
      rw [map_sub]; linear_combination (norm := abel_nf) this) (fun P => by
      have := congrFun (congrArg Prod.snd h0) P
      simp only [Prod.snd_add, Pi.add_apply, triv] at this
      linear_combination (norm := abel_nf) this) hR.cm.le
    obtain ⟨_, -, hun⟩ := hF.2.2 (DualNumberObject D) _ _ (frm_one D hF hW hR hQ u'.1).1 (frm_one D hF hW hR hQ u'.1).2
    exact Subtype.ext ((hun u.1 ⟨_, I0_one D _, h1, h2⟩).trans (hun u'.1 ⟨1, (one_iff D).2 (map_one _),
      fun g _ => by simp [cj], fun P => by simp⟩).symm)
  subst hu
  have h1 : triv D T β y = triv D T β' y' := add_left_cancel h0
  obtain ⟨P₀, hP₀⟩ := hR.ne
  have hβ : β = β' := congrFun (congrArg Prod.snd h1) ⟨P₀, hP₀⟩
  subst hβ
  have := congrFun (congrArg Prod.fst h1) ⟨c, hc⟩
  simp only [triv, hc', if_false, add_right_inj] at this
  have hy : y = y' := by simpa using congrFun (congrFun this ⟨0, ha⟩) ⟨0, ha⟩
  rw [hy]

end RankTwoModularityLifting.LI.df4

open _root_.PolarisedDeformation _root_.PolarisedDeformation.df4 in
theorem RankTwoModularityLifting.LI.D.gen (hS : _root_.PolarisedDeformation.D.Schur) (hW : RankTwoModularityLifting.LI.D.TWb) (hA : RankTwoModularityLifting.LI.D.AdEx) : RankTwoModularityLifting.LI.D.Gen := by
  intro l a _ E F L T ρb D q N g Q e Rv ρv C r γ f hR hQ he hL hF hC hfin hdim
  have : Finite D.k := fin_k hR.fd
  have hs := ((hA l a E F L T ρb hR).2 D).1
  rw [span_Zc_eq_framedCocycleSubspace] at hfin hdim
  have : Finite (FramedCocycleSubspace F D.ad T Q.set e) := Module.finite_of_finite D.k
  have h1 := RankTwoModularityLifting.LI.df4.count1 hS hW hR hs hQ he hL hF hC
  rw [card_eq_card_pow_finrank (k := D.k) (V := FramedCocycleSubspace F D.ad T Q.set e), card_mat] at h1
  have hk : 1 < Nat.card D.k := Finite.one_lt_card
  have h2 : Nat.card (U D f) ≤ Nat.card D.k ^ g := by
    have := h1.trans (Nat.pow_le_pow_right hk.le hdim)
    rw [pow_add, pow_add, pow_one, sq] at this
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right this (by omega))
      (pow_pos (by omega) _)
  obtain ⟨g0, y, hy, hm, hc⟩ := exists_generators_maximalIdeal_card_eq (D := D) f
  rw [hc, Nat.pow_le_pow_iff_right hk] at h2
  refine ⟨fun i => if h : i.1 < g0 then y ⟨i, h⟩ else 0, fun i => by
    dsimp only
    split_ifs
    · exact hy _
    · exact zero_mem _, hm.trans ?_⟩
  congr 2
  refine le_antisymm ((Ideal.span_le).2 fun _ ⟨j, e⟩ => Ideal.subset_span ⟨⟨j, by omega⟩, by
    simp [← e]⟩) ((Ideal.span_le).2 fun _ ⟨i, e⟩ => ?_)
  rw [← e]
  dsimp only
  split_ifs
  · exact Ideal.subset_span ⟨_, rfl⟩
  · exact zero_mem _
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}
theorem chebotarev_frobenius_cyclotomicSubgroup (hR : Res F L T E ρb) (N : ℕ) {g : G} (hg : g ∈ CyclotomicLayerGaloisGroup L l N) (Nc : Fld)
    [FiniteDimensional ℚ Nc] (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ P) ∧ loc F P ≤ CyclotomicLayerGaloisGroup L l N ∧
      IsFrob F P φ ∧ g⁻¹ * φ ∈ Gal Nc ∧ ρb φ = ρb g := by
  obtain ⟨N₀, hN₀, hN₁⟩ := hR.ovr.2.1
  haveI := hR.cm.fd; haveI := hN₀
  haveI := fd_cyc (n := l ^ (N + 2)) (pow_pos hl.out.pos _)
  obtain ⟨N', hN'fd, hle, hnorm⟩ := exists_normal (L ⊔ N₀ ⊔ Nc ⊔ AutomorphyLiftingStatement.cyc (l ^ (N + 2)))
  have hL : Gal N' ≤ Gal L := Gal_anti (le_trans (le_sup_left.trans (le_sup_left.trans le_sup_left)) hle)
  have hN0 : Gal N' ≤ Gal N₀ := Gal_anti (le_trans (le_sup_right.trans (le_sup_left.trans le_sup_left)) hle)
  have hNc : Gal N' ≤ Gal Nc := Gal_anti (le_trans (le_sup_right.trans le_sup_left) hle)
  have hcy : Gal N' ≤ Gal (AutomorphyLiftingStatement.cyc (l ^ (N + 2))) := Gal_anti (le_trans le_sup_right hle)
  have hGM : Gal N' ≤ CyclotomicLayerGaloisGroup L l N := le_inf hL hcy
  have hFN : F ≤ N' := le_trans hR.cm.le (le_trans (le_sup_left.trans (le_sup_left.trans le_sup_left)) hle)
  have hgF : g ∈ Gal F := cm_sub hR.cm hg.1
  obtain ⟨P, hP, hPB, hIne, φ, hφ, hφg⟩ :=
    WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ F N' hN'fd ⟨hFN, fun x _ h hh => hnorm x h hh⟩ g hgF B hB
  have hgφ : g⁻¹ * φ ∈ Gal N' := by simpa using (Gal N').inv_mem hφg
  have hφGM : φ ∈ CyclotomicLayerGaloisGroup L l N := by simpa using (CyclotomicLayerGaloisGroup L l N).mul_mem hg (hGM hgφ)
  have hρ : ρb φ = ρb g := by
    rw [show φ = g * (g⁻¹ * φ) by group, hR.ovr.1 _ hg.1 _ (hL hgφ), hN₁ _ (hL hgφ) (hN0 hgφ), mul_one]
  refine ⟨P, φ, hP, hPB, fun x hx => ?_, hφ, hNc hgφ, hρ⟩
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hR.cm.tr.1 }
  haveI := hP
  obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc N' hFN hφ hx.2 hx.1
  exact (CyclotomicLayerGaloisGroup L l N).mul_mem ((CyclotomicLayerGaloisGroup L l N).mul_mem ((CyclotomicLayerGaloisGroup L l N).pow_mem hφGM j) (hGM (hIne hi))) (hGM hn)
end LI.df3
end
section
open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad IsAdequateWithEigenvalues)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}
variable (D : Ad E F L ρb) (hR : Res F L T E ρb) (hA : IsAdequateWithEigenvalues L E ρb) (N : ℕ)
variable {c : Gal F → Matrix (Fin a) (Fin a) D.k}
  (hc : ∀ g h : Gal F, c (g * h) = c g + D.ad' g (c h))
include hR hA hc
theorem new_place (hsm : ∃ Nc : Fld, FiniteDimensional ℚ Nc ∧ ∀ g : Gal F, (g : G) ∈ Gal Nc → c g = 0)
    {h₀ : Gal F} (hh₀ : (h₀ : G) ∈ CyclotomicLayerGaloisGroup L l N) (h₀1 : ρb h₀ = 1) (hch : c h₀ ≠ 0)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ P φ α e, IsTaylorWilesPlace D N B P φ α e ∧ ∃ hφ : φ ∈ Gal F, (e * c ⟨φ, hφ⟩).trace ≠ 0 := by
  obtain ⟨τ, hτ, hord, α, e, he1, he2, he3, htr⟩ := exists_trace_projector_cocycle_ne_zero_of_adequate D hR hA N hc hh₀ h₀1 hch
  have hτL : (τ : G) ∈ Gal L := hτ.1
  have hne : e ≠ 0 := fun h0 => htr (by rw [h0, Matrix.zero_mul, Matrix.trace_zero])
  obtain ⟨o, ho⟩ := hA.eig τ hτL α (root_of he1 hne)
  obtain ⟨α', hα'⟩ : ∃ α', D.ι α' = α := by
    have : α ∈ D.ι.range := by rw [D.rng]; exact ⟨o, ho⟩
    exact this
  obtain ⟨π, hπ, hπ1, hπz⟩ := exists_retr D.ι htr
  set σ' := (D.ρ τ).val
  have hσ : σ'.map D.ι = (ρb τ).val := rho_map D hτL
  set e' := e.map π
  have p1 : σ' * e' = α' • e' := by
    rw [← desc_l hπ, hσ, he1, ← hα', desc_smul hπ]
  have p2 : e' * σ' = α' • e' := by
    rw [← desc_r hπ, hσ, he2, ← hα', desc_smul hπ]
  have p3 : ∀ v, σ' *ᵥ v = α' • v → e' *ᵥ v = v := fun v hv => by
    rw [desc_vec hπ hπ1]
    have : (ρb τ).val *ᵥ (fun j => D.ι (v j)) = α • fun j => D.ι (v j) := by
      ext i
      have := congrArg (fun w => D.ι (w i)) hv
      simp only [Pi.smul_apply, smul_eq_mul, map_mul] at this
      rw [RingHom.map_mulVec, hσ] at this
      rw [Pi.smul_apply, smul_eq_mul, ← hα']; exact this
    rw [he3 _ this]
    ext i; exact pi_map D.ι hπ hπ1 (v i)
  have p4 : e' * e' = e' := by
    classical
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec]
    apply p3
    rw [Matrix.mulVec_mulVec, p1, Matrix.smul_mulVec]
  have p5 : (e' * c τ).trace ≠ 0 := by rw [← desc_tr hπ]; exact hπz
  obtain ⟨Nc, hNc, hcN⟩ := hsm
  obtain ⟨P, φ, hP, hPB, hloc, hφ, hτφ, hρ⟩ := chebotarev_frobenius_cyclotomicSubgroup hR N hτ Nc B hB
  have hφF : φ ∈ Gal F := hφ.1
  have hcφ : c ⟨φ, hφF⟩ = c τ := by
    have h1 : (⟨φ, hφF⟩ : Gal F) = τ * ⟨(τ : G)⁻¹ * φ, (Gal F).mul_mem ((Gal F).inv_mem τ.2) hφF⟩ :=
      Subtype.ext (by simp)
    rw [h1, hc, hcN ⟨(τ : G)⁻¹ * φ, (Gal F).mul_mem ((Gal F).inv_mem τ.2) hφF⟩ hτφ, map_zero, add_zero]
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hR.cm.tr.1 }
  haveI := hP
  have hφL : φ ∈ Gal L := (hloc ⟨frob_Dec hφ, hφF⟩).1
  have hρ' : D.ρ φ = D.ρ τ := generalLinearGroup_map_injective₂ D.ι (by
    show push D.ι D.ρ φ = push D.ι D.ρ τ
    rw [D.ρ_eq φ hφL, D.ρ_eq τ hτL, hρ])
  refine ⟨P, φ, o, e', ⟨hP, hPB, hloc, hφ, by rw [hρ]; exact hord, by rw [hρ, ho]; exact root_of he1 hne,
    α', by rw [hα', ho], ?_⟩, hφF, by rw [hcφ]; exact p5⟩
  rw [hρ']
  exact ⟨p4, p1, p2, p3⟩
end LI.df3
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad IsAdequateWithEigenvalues)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}
theorem pad_place (D : Ad E F L ρb) (hR : Res F L T E ρb) (N : ℕ) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) : ∃ P φ, IsTaylorWilesPlace D N B P φ 1 1 := by
  obtain ⟨P, φ, hP, hPB, hloc, hφ, -, hρ⟩ := chebotarev_frobenius_cyclotomicSubgroup hR N (CyclotomicLayerGaloisGroup L l N).one_mem ⊥ B hB
  rw [hR.ovr.1.one] at hρ
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hR.cm.tr.1 }
  haveI := hP
  have hφL : φ ∈ Gal L := (hloc ⟨frob_Dec hφ, hφ.1⟩).1
  have hρ' : D.ρ φ = 1 := rho_one_of D hR hφL hρ
  haveI : Nonempty (Fin a) := ⟨⟨0, hR.pos⟩⟩
  refine ⟨P, φ, hP, hPB, hloc, hφ, by rw [hρ, orderOf_one]; exact hl.out.not_dvd_one, ?_, 1,
    by rw [map_one, map_one], ?_⟩
  · rw [hρ, map_one, Polynomial.IsRoot.def, Matrix.eval_charpoly, Units.val_one]
    simp
  · rw [hρ']
    refine ⟨Matrix.one_mul 1, by simp, by simp, fun v _ => Matrix.one_mulVec v⟩
end LI.df3
end
section
open scoped Matrix Pointwise
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad TaylorWilesData₂)
export _root_.PolarisedDeformation.df3 (mem_set not_same pr)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb) (hR : Res F L T E ρb)
include hR
lemma taylorWilesSnoc_admissible {N m : ℕ} {B : Finset ℕ} (Q : TaylorWilesData₂ E m) (e : Ideal Zb → Matrix (Fin a) (Fin a) D.k)
    (hQ : Q.Ok F L T ρb N) (hP : D.Prj Q e) {P' : Ideal Zb} {φ' : G} {α' : OE E}
    {e'' : Matrix (Fin a) (Fin a) D.k} (hpl : IsTaylorWilesPlace D N B P' φ' α' e'')
    (hB : ∀ P ∈ T ∪ Q.set, pr P ∈ B) :
    (taylorWilesSnoc Q P' φ' α').Ok F L T ρb N ∧ D.Prj (taylorWilesSnoc Q P' φ' α') (Function.update e P' e'') ∧
      P' ∉ Q.set := by
  obtain ⟨hmax, hPB, hloc, hfr, hss, heig, hprj⟩ := hpl
  have hns : ∀ P ∈ T ∪ Q.set, P.IsMaximal → ¬ Same F P P' ∧ ¬ Same F P' P :=
    fun P hP hm => not_same hm (hB P hP) hPB
  have hQm : ∀ i, Q.P i ∈ T ∪ Q.set := fun i => Finset.mem_union_right _ (mem_set.2 ⟨i, rfl⟩)
  have hnQ : P' ∉ Q.set := fun h => by
    obtain ⟨i, rfl⟩ := mem_set.1 h
    exact (hns _ (hQm i) (hQ.max i)).1 ⟨1, (Gal F).one_mem, by rw [one_smul]⟩
  have hne : ∀ i, Q.P i ≠ P' := fun i h => hnQ (mem_set.2 ⟨i, h⟩)
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩,
    fun i => ?_, hnQ⟩
  · cases i using Fin.lastCases with
    | last => simpa [taylorWilesSnoc] using hmax
    | cast i => simpa [taylorWilesSnoc] using hQ.max i
  · cases i using Fin.lastCases with
    | last => exact fun P hP h => (hns P (Finset.mem_union_left _ hP) (hR.reps.1 P hP)).1 (by simpa [taylorWilesSnoc] using h)
    | cast i => simpa [taylorWilesSnoc] using hQ.out i
  · cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => intro; rfl
      | cast j => intro h; exact absurd (by simpa [taylorWilesSnoc] using h) (hns _ (hQm j) (hQ.max j)).2
    | cast i =>
      cases j using Fin.lastCases with
      | last => intro h; exact absurd (by simpa [taylorWilesSnoc] using h) (hns _ (hQm i) (hQ.max i)).1
      | cast j => intro h; rw [hQ.inj i j (by simpa [taylorWilesSnoc] using h)]
  · cases i using Fin.lastCases with
    | last => simpa [taylorWilesSnoc, CyclotomicLayerGaloisGroup] using hloc
    | cast i => simpa [taylorWilesSnoc] using hQ.split i
  · cases i using Fin.lastCases with
    | last => simpa [taylorWilesSnoc] using hfr
    | cast i => simpa [taylorWilesSnoc] using hQ.frob i
  · cases i using Fin.lastCases with
    | last => simpa [taylorWilesSnoc] using hss
    | cast i => simpa [taylorWilesSnoc] using hQ.ss i
  · cases i using Fin.lastCases with
    | last => simpa [taylorWilesSnoc] using heig
    | cast i => simpa [taylorWilesSnoc] using hQ.eig i
  · cases i using Fin.lastCases with
    | last => simpa [taylorWilesSnoc] using hprj
    | cast i =>
      have := hP i
      simpa [taylorWilesSnoc, Function.update_of_ne (hne i)] using this
end LI.df3
end
section
open scoped Matrix Pointwise
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad IsAdequateWithEigenvalues TaylorWilesData₂)
export _root_.PolarisedDeformation.df3 (W0 pr)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)
variable (hR : Res F L T E ρb) (hA : IsAdequateWithEigenvalues L E ρb) (N : ℕ)
include hR hA
theorem claim (hfin : Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T ∅ fun _ => 0)))
    (hW : finrank D.k (W0 (T := T) D N) ≤ a ^ 2 + if l = 2 then 1 else 0) (m : ℕ) :
    ∃ (Q : TaylorWilesData₂ E m) (e : Ideal Zb → Matrix (Fin a) (Fin a) D.k), Q.Ok F L T ρb N ∧ D.Prj Q e ∧
      (finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T Q.set fun P => D.B (e P))) ≤
          a ^ 2 + (if l = 2 then 1 else 0) ∨
        finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T Q.set fun P => D.B (e P))) + m ≤
          finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T ∅ fun _ => 0))) := by
  set V0 := Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T ∅ fun _ => 0)
  have hV : ∀ {q : ℕ} (Q : TaylorWilesData₂ E q) (e : Ideal Zb → Matrix (Fin a) (Fin a) D.k),
      Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T Q.set fun P => D.B (e P)) ≤ V0 :=
    fun Q e => Submodule.span_mono (ZD_subset_ZD_empty D _)
  induction m with
  | zero =>
    refine ⟨TaylorWilesData₂.nil E, fun _ => 0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0,
      Or.inr ?_⟩
    rw [add_zero]; exact Submodule.finrank_mono (hV _ _)
  | succ m ih =>
    obtain ⟨Q, e, hQ, hP, hd⟩ := ih
    classical
    let B := (T ∪ Q.set).image pr
    have hB : ∀ p ∈ B, p.Prime := fun p hp => by
      obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact prime_pr P
    have hBm : ∀ P ∈ T ∪ Q.set, pr P ∈ B := fun P hP => Finset.mem_image_of_mem _ hP
    haveI := Module.Finite.of_injective (Submodule.inclusion (hV Q e)) (Submodule.inclusion_injective _)
    have hmono : ∀ {P' φ' α' e''}, P' ∉ Q.set →
        Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T (taylorWilesSnoc Q P' φ' α').set
          fun P => D.B (Function.update e P' e'' P)) ≤
        Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T Q.set fun P => D.B (e P)) := fun {P' _ _ _} hn =>
      Submodule.span_mono (ZD_subset_of_subset (fun P hP => mem_set_snoc.2 (Or.inl hP))
        (fun P hP => by rw [Function.update_of_ne (fun h : P = P' => hn (h ▸ hP))]))
    by_cases hs : finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T Q.set fun P => D.B (e P))) ≤
        a ^ 2 + (if l = 2 then 1 else 0)
    · obtain ⟨P', φ', hpl⟩ := pad_place D hR N B hB
      obtain ⟨hQ', hP', hn⟩ := taylorWilesSnoc_admissible D hR Q e hQ hP hpl hBm
      exact ⟨_, _, hQ', hP', Or.inl ((Submodule.finrank_mono (hmono hn)).trans hs)⟩
    have h2 := hd.resolve_left hs
    obtain ⟨c, hcz, hcW⟩ : ∃ c ∈ GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T Q.set (fun P => D.B (e P)), c ∉ W0 (T := T) D N := by
      by_contra hcon
      push Not at hcon
      haveI := Module.Finite.of_injective (Submodule.inclusion (show W0 (T := T) D N ≤ V0 from
        fun c hc => hc.1)) (Submodule.inclusion_injective _)
      exact hs ((Submodule.finrank_mono (Submodule.span_le.2 hcon)).trans hW)
    have hc0 : c ∈ V0 := Submodule.subset_span (ZD_subset_ZD_empty D _ hcz)
    obtain ⟨h, hh, hh1, hch⟩ : ∃ h : Gal F, (h : G) ∈ CyclotomicLayerGaloisGroup L l N ∧ ρb h = 1 ∧ c h ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hcW ⟨hc0, hcon⟩
    obtain ⟨P', φ', α', e'', hpl, hφ, htr⟩ := new_place D hR hA N hcz.1.1 hcz.1.2 hh hh1 hch B hB
    obtain ⟨hQ', hP', hn⟩ := taylorWilesSnoc_admissible D hR Q e hQ hP hpl hBm
    refine ⟨_, _, hQ', hP', Or.inr ?_⟩
    have hlt : Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T (taylorWilesSnoc Q P' φ' α').set
          fun P => D.B (Function.update e P' e'' P)) <
        Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T Q.set fun P => D.B (e P)) := by
      refine lt_of_le_of_ne (hmono hn) fun heq => ?_
      have hc : c ∈ Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T Q.set fun P => D.B (e P)) :=
        Submodule.subset_span hcz
      rw [← heq] at hc
      let f : (Gal F → Matrix (Fin a) (Fin a) D.k) →ₗ[D.k] D.k :=
        D.B e'' ∘ₗ LinearMap.proj (R := D.k) (φ := fun _ : Gal F => Matrix (Fin a) (Fin a) D.k) ⟨φ', hφ⟩
      have hle : Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T (taylorWilesSnoc Q P' φ' α').set
          fun P => D.B (Function.update e P' e'' P)) ≤ LinearMap.ker f := by
        refine Submodule.span_le.2 fun c' hc' => ?_
        have := hc'.2.2 P' (mem_set_snoc.2 (Or.inr rfl)) ⟨φ', hφ⟩ hpl.2.2.2.1
        simpa [f, Function.update_self] using this
      apply htr
      have := hle hc
      simpa [f, D.B_eq] using this
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
end LI.df3
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Pointwise
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad IsAdequateWithEigenvalues)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)
variable (hR : Res F L T E ρb) (hA : IsAdequateWithEigenvalues L E ρb) (N : ℕ)
variable {c : Gal F → Matrix (Fin a) (Fin a) D.k}
  (hc : ∀ g h : Gal F, c (g * h) = c g + D.ad' g (c h))
  (hK : ∀ h : Gal F, (h : G) ∈ CyclotomicLayerGaloisGroup L l N → ρb h = 1 → c h = 0)
include hR hA hc hK
theorem coboundary_on_cyclotomicSubgroup : ∃ X : Matrix (Fin a) (Fin a) D.k, ∀ g : Gal F, (g : G) ∈ CyclotomicLayerGaloisGroup L l N →
    c g = (D.ρ g).val * X * (D.ρ g)⁻¹.val - X := by
  classical
  have hGL : ∀ {g : G}, g ∈ CyclotomicLayerGaloisGroup L l N → g ∈ Gal L := fun hg => hg.1
  have hwd : ∀ g g' : Gal F, (g : G) ∈ CyclotomicLayerGaloisGroup L l N → (g' : G) ∈ CyclotomicLayerGaloisGroup L l N → ρb g = ρb g' → c g = c g' := by
    intro g g' hg hg' he
    have hu : ((g⁻¹ * g' : Gal F) : G) ∈ CyclotomicLayerGaloisGroup L l N := (CyclotomicLayerGaloisGroup L l N).mul_mem ((CyclotomicLayerGaloisGroup L l N).inv_mem hg) hg'
    have hu1 : ρb ((g⁻¹ * g' : Gal F) : G) = 1 := by
      show ρb ((g : G)⁻¹ * g') = 1
      rw [hR.ovr.1 _ ((Gal L).inv_mem (hGL hg)) _ (hGL hg'), hR.ovr.1.inv (hGL hg), he, inv_mul_cancel]
    rw [show g' = g * (g⁻¹ * g') by group, hc, hK _ hu hu1, map_zero, add_zero]
  let ct : GL (Fin a) (kl l) → Matrix (Fin a) (Fin a) (kl l) := fun x =>
    if h : ∃ g : Gal F, (g : G) ∈ CyclotomicLayerGaloisGroup L l N ∧ ρb g = x then (c (Classical.choose h)).map D.ι else 0
  have hct : ∀ g : Gal F, (g : G) ∈ CyclotomicLayerGaloisGroup L l N → ct (ρb g) = (c g).map D.ι := fun g hg => by
    have h : ∃ g' : Gal F, (g' : G) ∈ CyclotomicLayerGaloisGroup L l N ∧ ρb g' = ρb g := ⟨g, hg, rfl⟩
    simp only [ct, dif_pos h]
    rw [hwd _ g (Classical.choose_spec h).1 hg (Classical.choose_spec h).2]
  let S : Set (GL (Fin a) (kl l)) := ρb '' (Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l) : Subgroup G)
  have hS : ∀ x ∈ S, ∃ g : Gal F, (g : G) ∈ CyclotomicLayerGaloisGroup L l N ∧ ρb g = x := by
    rintro _ ⟨g₁, hg₁, rfl⟩
    obtain ⟨g, hg, he⟩ := im_eq hR hA N g₁ hg₁
    exact ⟨⟨g, cm_sub hR.cm (hGL hg)⟩, hg, he⟩
  have hcoc : ∀ x ∈ S, ∀ y ∈ S, ct (x * y) = ct x + x.val * ct y * x⁻¹.val := by
    intro x hx y hy
    obtain ⟨g, hg, rfl⟩ := hS x hx
    obtain ⟨g', hg', rfl⟩ := hS y hy
    rw [← hR.ovr.1 _ (hGL hg) _ (hGL hg'), show (g : G) * g' = ((g * g' : Gal F) : G) from rfl,
      hct _ ((CyclotomicLayerGaloisGroup L l N).mul_mem hg hg'), hct _ hg, hct _ hg', hc, Matrix.map_add D.ι (map_add D.ι),
      ad'_in D hR (cyclotomicLayerGaloisGroup_le N hg), conj_map D (hGL hg)]
  obtain ⟨X, hX⟩ := hA.adequate₂.2.1 ct fun x hx y hy => ⟨0, by rw [hcoc x hx y hy, zero_smul, add_zero]⟩
  have i0 : Fin a := ⟨0, hR.pos⟩
  let Dm : GL (Fin a) (kl l) → Matrix (Fin a) (Fin a) (kl l) := fun x => ct x - (x.val * X * x⁻¹.val - X)
  have hDm : ∀ x ∈ S, Dm x = Dm x i0 i0 • 1 := fun x hx => by
    obtain ⟨μ, hμ⟩ := hX x hx
    have : Dm x = μ • 1 := by simp only [Dm]; rw [hμ]; abel
    rw [this]; simp
  have hadd : ∀ x ∈ S, ∀ y ∈ S, Dm (x * y) = Dm x + Dm y := fun x hx y hy => by
    have h1 : Dm (x * y) = Dm x + x.val * Dm y * x⁻¹.val := by
      simp only [Dm]
      rw [hcoc x hx y hy, Units.val_mul, mul_inv_rev, Units.val_mul]
      have hxx : x⁻¹.val * x.val = 1 := x.inv_mul
      have hxx' : x.val * x⁻¹.val = 1 := x.mul_inv
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [h1, hDm y hy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, x.mul_inv]
  have hzero : ∀ x ∈ S, Dm x i0 i0 = 0 := hA.adequate₂.1 (fun x => Dm x i0 i0) fun x hx y hy => by
    show Dm (x * y) i0 i0 = Dm x i0 i0 + Dm y i0 i0
    rw [hadd x hx y hy, Matrix.add_apply]
  obtain ⟨π, hπ, hπ1, -⟩ := exists_retr D.ι one_ne_zero
  refine ⟨X.map π, fun g hg => ?_⟩
  have h1 : (c g).map D.ι = (ρb g).val * X * (ρb g)⁻¹.val - X := by
    have := hDm _ ⟨g, cyclotomicLayerGaloisGroup_le N hg, rfl⟩
    rw [hzero _ ⟨g, cyclotomicLayerGaloisGroup_le N hg, rfl⟩, zero_smul] at this
    simp only [Dm, sub_eq_zero] at this
    rw [← hct g hg, this]
  have h2 : c g = ((c g).map D.ι).map π := by ext i j; simp [pi_map D.ι hπ hπ1]
  rw [h2, h1, Matrix.map_sub π (map_sub π), ← rho_map D (hGL hg), ← rho_inv_map D (hGL hg),
    map_map_mul_mul_map hπ]
end LI.df3
end
section
open scoped Matrix Pointwise
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad IsAdequateWithEigenvalues)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)
variable (hR : Res F L T E ρb) (hA : IsAdequateWithEigenvalues L E ρb) (N : ℕ)
include hR hA
lemma irreducible_on_cyclotomicSubgroup : Irr (CyclotomicLayerGaloisGroup L l N) ρb :=
  hR.irr.of_im fun g hg => (im_eq hR hA N g hg)
lemma scal_of_comm (i0 : Fin a) {Y : Matrix (Fin a) (Fin a) D.k}
    (hY : ∀ h ∈ CyclotomicLayerGaloisGroup L l N, (D.ρ h).val * Y = Y * (D.ρ h).val) : Y = Y i0 i0 • 1 := by
  obtain ⟨μ, hμ⟩ := (irreducible_on_cyclotomicSubgroup hR hA N).schur hR.pos (Y.map D.ι) fun h hh => by
    rw [← rho_map D hh.1, ← Matrix.map_mul, ← Matrix.map_mul, hY h hh]
  have h1 : (Y i0 i0 • (1 : Matrix (Fin a) (Fin a) D.k)).map D.ι = Y.map D.ι := by
    have : D.ι (Y i0 i0) = μ := by
      have := congrFun (congrFun hμ i0) i0
      simpa using this
    rw [hμ, ← this]; ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  ext i j
  exact D.ι.injective (congrFun (congrFun h1 i) j).symm
open Classical in
lemma ad'_one {g : G} (hg : g ∈ Gal F) :
    D.ad' g 1 = (if g ∈ Gal L then D.e g else -D.e g) • (1 : Matrix (Fin a) (Fin a) D.k) := by
  rw [D.tw g hg]
  split_ifs with hgL
  · rw [D.inn g hgL, Matrix.mul_one, Units.mul_inv]
  · obtain ⟨A, -, hX⟩ := D.out g hg hgL
    rw [hX, Matrix.transpose_one, Matrix.mul_one, Units.mul_inv, smul_neg, neg_smul]
variable {c : Gal F → Matrix (Fin a) (Fin a) D.k}
  (hc : ∀ g h : Gal F, c (g * h) = c g + D.ad' g (c h))
  {X : Matrix (Fin a) (Fin a) D.k}
  (hX : ∀ g : Gal F, (g : G) ∈ CyclotomicLayerGaloisGroup L l N → c g = (D.ρ g).val * X * (D.ρ g)⁻¹.val - X)
include hc hX
lemma cocycle_sub_coboundary_mul (g h : Gal F) : c (g * h) - (D.ad' (g * h : Gal F) X - X) =
    (c g - (D.ad' g X - X)) + D.ad' g (c h - (D.ad' h X - X)) := by
  rw [hc, show ((g * h : Gal F) : G) = g * h from rfl, ad'_hom D hR g.2 h.2, map_sub, map_sub]
  abel
lemma cocycle_sub_coboundary_eq_zero (h : Gal F) (hh : (h : G) ∈ CyclotomicLayerGaloisGroup L l N) : c h - (D.ad' h X - X) = 0 := by
  rw [hX h hh, ad'_in D hR (cyclotomicLayerGaloisGroup_le N hh), sub_self]
lemma cocycle_sub_coboundary_scalar (i0 : Fin a) (g : Gal F) :
    c g - (D.ad' g X - X) = (c g - (D.ad' g X - X)) i0 i0 • 1 := by
  apply scal_of_comm D hR hA N i0
  intro h hh
  let h' : Gal F := ⟨h, cm_sub hR.cm hh.1⟩
  let u : Gal F := g⁻¹ * h' * g
  have hu : (u : G) ∈ CyclotomicLayerGaloisGroup L l N := by
    have := conj_mem_cyclotomicSubgroup hR (g⁻¹ : Gal F).2 hh
    simpa [u, h'] using this
  have e1 := cocycle_sub_coboundary_mul D hR hA N hc hX h' g
  have e2 := cocycle_sub_coboundary_mul D hR hA N hc hX g u
  rw [show h' * g = g * u by simp only [u]; group] at e1
  rw [cocycle_sub_coboundary_eq_zero D hR hA N hc hX u hu, map_zero, add_zero] at e2
  rw [e2, cocycle_sub_coboundary_eq_zero D hR hA N hc hX h' hh, zero_add, ad'_in D hR (cyclotomicLayerGaloisGroup_le N hh)] at e1
  have hinv : (D.ρ h)⁻¹.val * (D.ρ h).val = 1 := Units.inv_mul _
  calc (D.ρ h).val * (c g - (D.ad' g X - X))
      = (D.ρ h).val * (c g - (D.ad' g X - X)) * (D.ρ h)⁻¹.val * (D.ρ h).val := by
        rw [Matrix.mul_assoc _ (D.ρ h)⁻¹.val, hinv, Matrix.mul_one]
    _ = (c g - (D.ad' g X - X)) * (D.ρ h).val := by rw [← e1]
end LI.df3
end
section
open scoped Matrix Pointwise
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad)
export _root_.PolarisedDeformation.df3 (kap)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)
variable (hR : Res F L T E ρb)
include hR
lemma comm_L {x y : G} (hx : x ∈ Gal F) (hy : y ∈ Gal F) : x⁻¹ * y⁻¹ * x * y ∈ Gal L := by
  by_cases hxL : x ∈ Gal L
  · rw [mul_assoc x⁻¹, mul_assoc]
    exact (Gal L).mul_mem ((Gal L).inv_mem hxL) (by simpa [mul_assoc] using cm_conj' hR.cm hy hxL)
  by_cases hyL : y ∈ Gal L
  · exact (Gal L).mul_mem (cm_conj' hR.cm hx ((Gal L).inv_mem hyL)) hyL
  have h1 : y * x ∈ Gal L := hR.cm.two y hy x hx hyL hxL
  have h2 : x * y ∈ Gal L := hR.cm.two x hx y hy hxL hyL
  rw [mul_assoc, show x⁻¹ * y⁻¹ = (y * x)⁻¹ by group]
  exact (Gal L).mul_mem ((Gal L).inv_mem h1) h2
lemma commutator_mem_cyclotomicSubgroup (N : ℕ) (g h : Gal F) : (((g * h)⁻¹ * (h * g) : Gal F) : G) ∈ CyclotomicLayerGaloisGroup L l N := by
  have e : (((g * h)⁻¹ * (h * g) : Gal F) : G) = (h : G)⁻¹ * (g : G)⁻¹ * h * g := by
    simp [mul_assoc]
  rw [e]
  refine ⟨comm_L hR h.2 g.2, mem_cyc_iff.2 ?_⟩
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (kap l (N + 2) (h : G))⁻¹]
  group
end LI.df3
end
section
open scoped Matrix Pointwise
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad IsAdequateWithEigenvalues lam)
export _root_.PolarisedDeformation.df3 (Phi W0 chi dl)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)
variable (hR : Res F L T E ρb) (hA : IsAdequateWithEigenvalues L E ρb) (N : ℕ)
include hR hA
theorem decomp {c : Gal F → Matrix (Fin a) (Fin a) D.k} (hcW : c ∈ W0 (T := T) D N) :
    ((∃ g₀ : Gal F, chi D g₀ ≠ 1) → c ∈ LinearMap.range (dl D)) ∧
    ((∀ g : Gal F, chi D g = 1) → c ∈ LinearMap.range (dl D) ⊔ (Lam D N).map (Phi D)) := by
  have hc := cocycle_of_mem_span_ZD D hcW.1
  obtain ⟨X, hX⟩ := coboundary_on_cyclotomicSubgroup D hR hA N hc hcW.2
  have i0 : Fin a := ⟨0, hR.pos⟩
  set cp : Gal F → Matrix (Fin a) (Fin a) D.k := fun g => c g - (D.ad' g X - X) with hcp
  set lam : Gal F → D.k := fun g => cp g i0 i0 with hlam
  have hsc : ∀ g, cp g = lam g • 1 := cocycle_sub_coboundary_scalar D hR hA N hc hX i0
  have hGM0 : ∀ h : Gal F, (h : G) ∈ CyclotomicLayerGaloisGroup L l N → lam h = 0 := fun h hh => by
    simp only [hlam, hcp, cocycle_sub_coboundary_eq_zero D hR hA N hc hX h hh, Matrix.zero_apply]
  have hrel : ∀ g h : Gal F, lam (g * h) = lam g + chi D g * lam h := fun g h => by
    have e := cocycle_sub_coboundary_mul D hR hA N hc hX g h
    have e' : cp (g * h) = cp g + D.ad' g (cp h) := e
    rw [hsc h, map_smul, ad'_one D hR hA g.2] at e'
    have := congrFun (congrFun e' i0) i0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    show cp (g * h) i0 i0 = cp g i0 i0 + chi D g * cp h i0 i0
    rw [this, mul_comm]; rfl
  have hcomm : ∀ g h : Gal F, lam (g * h) = lam (h * g) := fun g h => by
    have hu := commutator_mem_cyclotomicSubgroup hR N g h
    have e := cocycle_sub_coboundary_mul D hR hA N hc hX (g * h) ((g * h)⁻¹ * (h * g))
    have e' : cp (g * h * ((g * h)⁻¹ * (h * g))) = cp (g * h) + D.ad' (g * h : Gal F) (cp _) := e
    rw [hsc ((g * h)⁻¹ * (h * g)), hGM0 _ hu, zero_smul, map_zero, add_zero,
      show g * h * ((g * h)⁻¹ * (h * g)) = h * g by group] at e'
    simp only [hlam]; rw [e']
  have hdec : ∀ g, c g = (D.ad' g X - X) + lam g • 1 := fun g => by
    rw [← hsc g]; simp only [hcp]; abel
  refine ⟨fun ⟨g₀, hg₀⟩ => ?_, fun hχ => ?_⟩
  · have hne : chi D g₀ - 1 ≠ 0 := sub_ne_zero.2 hg₀
    have hl : ∀ h, lam h = (chi D h - 1) * (lam g₀ / (chi D g₀ - 1)) := fun h => by
      have e := hcomm g₀ h
      rw [hrel, hrel] at e
      field_simp
      linear_combination e
    refine ⟨X + (lam g₀ / (chi D g₀ - 1)) • 1, funext fun g => ?_⟩
    simp only [dl, LinearMap.coe_mk, AddHom.coe_mk]
    have hone : D.ad' g 1 = chi D g • (1 : Matrix (Fin a) (Fin a) D.k) := ad'_one D hR hA g.2
    rw [hdec g, hl g, map_add, map_smul, hone]
    module
  · have hL : lam ∈ Lam D N := ⟨fun g h => by rw [hrel, hχ g, one_mul], hGM0⟩
    have : c = dl D X + Phi D lam := funext fun g => by
      rw [hdec g]; rfl
    rw [this]
    exact Submodule.add_mem_sup ⟨X, rfl⟩ (Submodule.mem_map_of_mem hL)
end LI.df3
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Pointwise
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad IsAdequateWithEigenvalues)
export _root_.PolarisedDeformation.df3 (mem_Gal_cyc)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)
variable (hR : Res F L T E ρb) (hA : IsAdequateWithEigenvalues L E ρb) (N : ℕ)
include hR hA
theorem lam_bound : Module.Finite D.k (Lam D N) ∧
    finrank D.k (Lam D N) ≤ 1 + (if l = 2 then 1 else 0) := by
  obtain ⟨g₀, hg₀, hgen⟩ := exists_gen (m := N + 2 - ee l) ee_ne_zero₄ ee_add_two_le_mul _ (gal_inf_cyclotomic_le_cyclotomic_pow hR hA)
  rw [exp_eq N] at hgen
  let g₀' : Gal F := ⟨g₀, cm_sub hR.cm hg₀.1⟩
  have fm : ∀ f ∈ Lam D N, ∀ (x : Gal F) (k : ℤ), f (x ^ k) = k • f x := fun f hf x k => by
    let φ : Gal F →* Multiplicative D.k :=
      { toFun := fun g => Multiplicative.ofAdd (f g)
        map_one' := by
          have := hf.1 1 1; rw [mul_one] at this
          simp only [ofAdd_eq_one]; linear_combination -this
        map_mul' := fun g h => by rw [hf.1]; rfl }
    have := map_zpow φ x k
    exact congrArg Multiplicative.toAdd this
  have vanish : ∀ f ∈ Lam D N, f g₀' = 0 → ∀ g : Gal F, (g : G) ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l) → f g = 0 := by
    intro f hf h0 g hg
    obtain ⟨k, hk⟩ := hgen g hg
    have hu : (((g₀' ^ k)⁻¹ * g : Gal F) : G) ∈ CyclotomicLayerGaloisGroup L l N := by
      refine ⟨?_, by simpa [g₀'] using hk⟩
      exact (Gal L).mul_mem ((Gal L).inv_mem ((Gal L).zpow_mem hg₀.1 k)) hg.1
    rw [show g = g₀' ^ k * ((g₀' ^ k)⁻¹ * g) by group, hf.1, fm f hf, h0, smul_zero, zero_add,
      hf.2 _ hu]
  have hchar : (l : D.k) = 0 := (setup D hR hR.pos).char
  by_cases h2 : l = 2
  · rw [if_pos h2]
    obtain ⟨s, hs, hsc⟩ := exists_conj_F hR
    have hsL := hR.cm.cx s hsc
    let s' : Gal F := ⟨s, hs⟩
    let ev : Lam D N →ₗ[D.k] D.k × D.k :=
      { toFun := fun f => (f.1 g₀', f.1 s'), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro f hf
      rw [LinearMap.mem_ker] at hf
      have h1 : f.1 g₀' = 0 := congrArg Prod.fst hf
      have h2' : f.1 s' = 0 := congrArg Prod.snd hf
      have hLv : ∀ g : Gal F, (g : G) ∈ Gal L → f.1 g = 0 := fun g hg => by
        refine vanish f.1 f.2 h1 g ⟨hg, mem_Gal_cyc.2 fun z hz => ?_⟩
        rw [h2] at hz
        have : (z - 1) * (z + 1) = 0 := by linear_combination hz
        rcases mul_eq_zero.1 this with h | h
        · rw [sub_eq_zero.1 h, map_one]
        · rw [eq_neg_of_add_eq_zero_left h, map_neg, map_one]
      ext g
      by_cases hg : (g : G) ∈ Gal L
      · exact hLv g hg
      · have : ((s'⁻¹ * g : Gal F) : G) ∈ Gal L :=
          hR.cm.two _ ((Gal F).inv_mem hs) _ g.2 (fun h => hsL (by simpa using (Gal L).inv_mem h)) hg
        show f.1 g = 0
        rw [show g = s' * (s'⁻¹ * g) by group, f.2.1, h2', hLv _ this, add_zero]
    refine ⟨Module.Finite.of_injective ev hinj, ?_⟩
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_prod, Module.finrank_self] at this
    omega
  · rw [if_neg h2, add_zero]
    let ev : Lam D N →ₗ[D.k] D.k :=
      { toFun := fun f => f.1 g₀', map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have h2k : ((2 * (l - 1) : ℕ) : D.k) ≠ 0 := by
      have hl1 : 1 ≤ l := hl.out.one_lt.le
      rw [Nat.cast_mul, Nat.cast_sub hl1, hchar, Nat.cast_ofNat, Nat.cast_one, zero_sub, mul_neg_one,
        neg_ne_zero]
      intro h
      haveI : CharP D.k l := (CharP.charP_iff_prime_eq_zero hl.out).2 hchar
      have := (CharP.cast_eq_zero_iff D.k l 2).1 (by exact_mod_cast h)
      exact h2 ((Nat.prime_dvd_prime_iff_eq hl.out Nat.prime_two).1 this)
    have hcard : Fintype.card (ZMod (l ^ 1))ˣ = l - 1 := by
      rw [ZMod.card_units_eq_totient, pow_one, Nat.totient_prime hl.out]
    have hinj : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro f hf
      rw [LinearMap.mem_ker] at hf
      ext g
      have hsq : ((g ^ 2 : Gal F) : G) ∈ Gal L := by
        by_cases hg : (g : G) ∈ Gal L
        · exact (Gal L).pow_mem hg 2
        · rw [sq]; exact hR.cm.two _ g.2 _ g.2 hg hg
      have hy : (((g ^ 2) ^ (l - 1) : Gal F) : G) ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l) := by
        refine ⟨(Gal L).pow_mem hsq _, ?_⟩
        have : ((((g ^ 2) ^ (l - 1) : Gal F) : G)) ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ 1)) := by
          rw [mem_cyc_iff, show ((((g ^ 2) ^ (l - 1) : Gal F) : G)) = (((g ^ 2 : Gal F) : G)) ^ (l - 1) by simp,
            map_pow, ← hcard, pow_card_eq_one]
        rwa [pow_one] at this
      have e1 := vanish f.1 f.2 hf _ hy
      rw [← pow_mul, ← zpow_natCast, fm f.1 f.2, natCast_zsmul, nsmul_eq_mul] at e1
      exact (mul_eq_zero.1 e1).resolve_left h2k
    refine ⟨Module.Finite.of_injective ev hinj, ?_⟩
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_self] at this
end LI.df3
end
section
open scoped Matrix Pointwise
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad IsAdequateWithEigenvalues)
export _root_.PolarisedDeformation.df3 (Phi W0 chi dl)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)
variable (hR : Res F L T E ρb) (hA : IsAdequateWithEigenvalues L E ρb) (N : ℕ)
include hR hA
theorem w0_bound (hfin : Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T ∅ fun _ => 0))) :
    finrank D.k (W0 (T := T) D N) ≤ a ^ 2 + if l = 2 then 1 else 0 := by
  have hfa : finrank D.k (Matrix (Fin a) (Fin a) D.k) = a ^ 2 := by
    rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, sq, mul_one]
  haveI : Module.Finite D.k (W0 (T := T) D N) := Module.Finite.of_injective
    (Submodule.inclusion (show W0 (T := T) D N ≤ _ from fun c hc => hc.1)) (Submodule.inclusion_injective _)
  have hr : finrank D.k (LinearMap.range (dl D)) ≤ a ^ 2 := hfa ▸ LinearMap.finrank_range_le _
  by_cases hχ : ∃ g₀ : Gal F, chi D g₀ ≠ 1
  · have hle : W0 (T := T) D N ≤ LinearMap.range (dl D) := fun c hc => (decomp D hR hA N hc).1 hχ
    exact (Submodule.finrank_mono hle).trans (hr.trans (Nat.le_add_right _ _))
  push Not at hχ
  have hle : W0 (T := T) D N ≤ LinearMap.range (dl D) ⊔ (Lam D N).map (Phi D) :=
    fun c hc => (decomp D hR hA N hc).2 hχ
  obtain ⟨hLf, hLr⟩ := lam_bound D hR hA N
  have hr' : finrank D.k (LinearMap.range (dl D)) + 1 ≤ a ^ 2 := by
    have h1 : (1 : Matrix (Fin a) (Fin a) D.k) ∈ LinearMap.ker (dl D) := by
      rw [LinearMap.mem_ker]
      funext g
      show D.ad' g 1 - 1 = 0
      rw [ad'_one D hR hA g.2]
      have := hχ g
      simp only [chi] at this
      rw [this, one_smul, sub_self]
    have h2 : LinearMap.ker (dl D) ≠ ⊥ := fun h => by
      rw [h, Submodule.mem_bot] at h1
      haveI : Nonempty (Fin a) := ⟨⟨0, hR.pos⟩⟩
      exact one_ne_zero h1
    have h3 : 0 < finrank D.k (LinearMap.ker (dl D)) :=
      Nat.pos_of_ne_zero fun h => h2 (Submodule.finrank_eq_zero.1 h)
    have := LinearMap.finrank_range_add_finrank_ker (dl D)
    omega
  have hm : finrank D.k ((Lam D N).map (Phi D)) ≤ finrank D.k (Lam D N) := Submodule.finrank_map_le _ _
  have hs := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range (dl D)) ((Lam D N).map (Phi D))
  have := Submodule.finrank_mono hle
  omega
end LI.df3
namespace LI.D
open _root_.PolarisedDeformation _root_.PolarisedDeformation.D
export _root_.PolarisedDeformation (Ad IsAdequateWithEigenvalues)
open _root_.PolarisedDeformation.df3 hiding conj_mem_cyclotomicLayerGaloisGroup ad'_hom ad'_in ad'_one ad'_triv ad_hom ad_one ad_rho_in ad_rho_out adjoint_smooth ad_triv exists_trace_ne_zero_of_adequate chebotarev_cyclotomicLayer claim cocycle_coboundary_on_cyclotomicLayer adjointCocycle_conj adjointCocycle_inv adjointCocycle_one adjointCocycle_mul_of_trivial commutator_mem_cyclotomicLayerGaloisGroup comm_L conj_A sub_coboundary_eq_zero_of_mem_cyclotomicLayer sub_coboundary_mul sub_coboundary_eq_smul_one decomp e_eq_one_of_mem_gal_cyc exA exists_conj_F taylorWilesSnoc_ok_and_prj fin_k gal_inf_le_gal_cyc_pow_ee im_eq irr_cyclotomicLayerGaloisGroup lam_bound new_place nonempty pad_place residualRepOverResidueField rho_inv rho_inv' rho_inv_eq rho_mul rho_one rho_one_of rk_conj scal_of_comm setup span_rho tw_clause two_clause w0_bound in
open _root_.RankTwoModularityLifting.LI.df3 in
theorem taylorWilesData_exist : TaylorWilesDataExist₃ := fun _ _ _ _ _ _ _ _ D q N hR hA hfin hq => by
  obtain ⟨Q, e, hQ, hP, hd⟩ := claim D hR hA N hfin (w0_bound D hR hA N hfin) q
  refine ⟨Q, e, hQ, hP, ?_⟩
  rcases hd with h | h
  · exact h
  · omega
end LI.D
end
end RankTwoModularityLifting
end
