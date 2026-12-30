import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant.Comparison
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant.Universal
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Completion
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EisensteinLadder.DeterminantLimits
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinLadder ArtinSoluble ArtinSoluble.Net ArtinSoluble.Model IsLocalRing Iwasawa Fld.Lev
open scoped TensorProduct
attribute [local simp] flaggedMatrixRep_apply

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O]
  {n : ℕ} {S : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))}

set_option maxHeartbeats 1600000 in
theorem exists_val (P : Th.ComplexesTheorems) (hC : Th.Carries S n) (h : IsChainPt 𝔰) (hF : Th.Fills S n) (T : F.Lev)
    (le : S.DeepLE T) {C : Type} [CommRing C] [IsNoetherianRing C] (v : Pt O (S.Tor (n + 1) × T.LevelClassGroup) C)
    (hv : S.Over 𝔰 v.fst) :
    ∃ c : C, (∃ u : (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup))ˣ,
        c - v u * ∏ i, (v.pull (mulTw le.le i)).zp T.zeta ∈ (S.eis O _).map v.fst) ∧
      ∀ (A : Type) [CommRing A] [CA.IsCNL A] {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra A R]
        (g : C →+* R) (Q : GPt F n R), Th.IsPointOfSheet (v.map g).fst → (v.map g).fst.centre ≤ 𝔰 → (v.map g).ContOver A →
        IsFlagged S A Q → Q.Above (v.map g).fst → ∀ ρ : MatRep F.G (Fin (n + 1)) R,
        (∀ a, ρ a = ((v.map g).snd.chr (T.toCl a) : R) • Q.mat a) →
        Ideal.span {g c} = ρ.selmerDetIdeal A T.set (T.set \ E.P) := by
  classical
  have hdeep := h.large
  have : CA.IsCNL (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) := {}
  obtain ⟨X, _, _, _, x, hx, hxc, hb⟩ := exists_base P h
  obtain ⟨Y, _, _, _, Q₀, mt, fl⟩ := exists_hat P hC h x hx hxc
  obtain ⟨J, gX, eX, hJ⟩ := hb C v.fst hv
  let I : Ideal C := (S.eis O _).map v.fst
  have : IsAdicComplete I C := hv.complete
  let algX : ∀ k, Algebra X (C ⧸ (J ⊔ I ^ (k + 1))) := fun _ => ((Ideal.Quotient.factor le_sup_left).comp gX).toAlgebra
  let algA : ∀ k, Algebra (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (C ⧸ (J ⊔ I ^ (k + 1))) := fun _ =>
    ((Ideal.Quotient.mk _).comp v).toAlgebra
  have scc : ∀ k, SMulCommClass X (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (C ⧸ (J ⊔ I ^ (k + 1))) := fun k =>
    ⟨fun a b c => by simp only [Algebra.smul_def, mul_left_comm]⟩
  have ex : ∀ k, x.map (algebraMap X (C ⧸ (J ⊔ I ^ (k + 1)))) =
      Pt.fst (algebraMap (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (C ⧸ (J ⊔ I ^ (k + 1)))) := fun k =>
    (congrArg (fun z : Pt O (S.Tor (n + 1)) (C ⧸ J) => z.map (Ideal.Quotient.factor le_sup_left)) eX).trans
      (RingHom.ext fun μ => rfl)
  have nil : ∀ k, S.eis O _ ^ (k + 1) ≤ RingHom.ker (x.map (algebraMap X (C ⧸ (J ⊔ I ^ (k + 1))))) := fun k μ hμ => by
    rw [ex]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Submodule.mem_sup_right
      ((Ideal.map_pow v.fst (S.eis O _) (k + 1)).le (Ideal.mem_map_of_mem v.fst hμ)))
  choose r hr er using fun k => exists_star le Q₀ fl (ex k) (k + 1) (nil k)
  let inL : ∀ k, (C ⧸ (J ⊔ I ^ (k + 1))) →+* (C ⧸ (J ⊔ I ^ (k + 1))) ⊗[X] Y := fun k => algebraMap _ _
  have inj : ∀ k, Function.Injective (inL k) := fun k => by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker,
      ← Ideal.map_bot (f := inL k), Ideal.comap_map_eq_self_of_faithfullyFlat]
  have cp : ∀ k, ∀ w ∉ T, ∀ φ : F.G, w.IsFrob F.G φ → (r k φ).charpolyRev =
      (((Th.hecke x (F.prime w)).map (algebraMap X (C ⧸ (J ⊔ I ^ (k + 1))))).comp
        (Polynomial.C (algebraMap (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (C ⧸ (J ⊔ I ^ (k + 1))) (uc T φ)) * Polynomial.X)).map (inL k) := fun k w hw φ hφ => by
    rw [er, Amitsur.charpolyRev_smul, ← AlgHom.coe_toRingHom, Amitsur.charpolyRev_map, mt w (fun m => hw (le.le m)) φ hφ,
      Polynomial.map_comp, Polynomial.map_map, Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    congr 2
    ext a
    simp [inL]
  have lek : ∀ k, J ⊔ I ^ (k + 1 + 1) ≤ J ⊔ I ^ (k + 1) := fun k =>
    sup_le_sup_left (Ideal.pow_le_pow_right (by omega)) _
  let πX : ∀ k, (C ⧸ (J ⊔ I ^ (k + 1 + 1))) →ₐ[X] (C ⧸ (J ⊔ I ^ (k + 1))) := fun k =>
    ⟨Ideal.Quotient.factor (lek k), fun a => by
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (gX a)
      show Ideal.Quotient.factor (lek k) (Ideal.Quotient.factor le_sup_left (gX a)) = Ideal.Quotient.factor le_sup_left (gX a)
      rw [← hb]; rfl⟩
  let Φ : ∀ k, ((C ⧸ (J ⊔ I ^ (k + 1 + 1))) ⊗[X] Y) →ₐ[Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)] ((C ⧸ (J ⊔ I ^ (k + 1))) ⊗[X] Y) := fun k =>
    ⟨(Algebra.TensorProduct.map (πX k) (AlgHom.id X Y)).toRingHom, fun a => by
      show Algebra.TensorProduct.map (πX k) (AlgHom.id X Y) (algebraMap _ _ a ⊗ₜ[X] 1) = algebraMap _ _ a ⊗ₜ[X] 1
      rfl⟩
  have comp : ∀ k g, (r (k + 1) g).map (Φ k) = r k g := fun k g => by
    ext a b
    simp only [er, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, AlgHom.commutes]
    rfl
  have stp : ∀ k g, r k g = 1 → IsNilpotent (r (k + 1) g - 1) := fun k g hg => by
    let K : Ideal ((C ⧸ (J ⊔ I ^ (k + 1 + 1))) ⊗[X] Y) :=
      (RingHom.ker (Ideal.Quotient.factor (lek k))).map (algebraMap _ _)
    have hK : ∀ i j, (r (k + 1) g - 1) i j ∈ K := fun i j => by
      have e : Φ k ((r (k + 1) g - 1) i j) = 0 := by
        have := congrFun (congrFun ((comp k g).trans hg) i) j
        simp only [Matrix.map_apply] at this
        rw [Matrix.sub_apply, map_sub, this, sub_eq_zero]
        by_cases c : i = j
        · subst c; simp only [Matrix.one_apply_eq, map_one]
        · simp only [Matrix.one_apply_ne c, map_zero]
      have := Algebra.TensorProduct.rTensor_ker (R := X) (S := X) (C := Y) (πX k) (Ideal.Quotient.factor_surjective (lek k))
      exact this.le e
    refine ⟨2, Matrix.ext fun i j => ?_⟩
    have z : K * K = ⊥ := by
      rw [← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mul_le]
      intro a ha b hb
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at ha hb
      rw [← map_mul, RingHom.mem_ker]
      refine (congrArg _ (Ideal.Quotient.eq_zero_iff_mem.2 ?_)).trans (map_zero _)
      have := Ideal.mul_mem_mul ha hb
      rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup] at this
      refine SetLike.le_def.1 (sup_le (sup_le ((Ideal.mul_le_inf.trans inf_le_left).trans le_sup_left)
        ((Ideal.mul_le_inf.trans inf_le_left).trans le_sup_left)) (sup_le ((Ideal.mul_le_inf.trans inf_le_right).trans le_sup_left) ?_)) this
      rw [← pow_add]
      exact (Ideal.pow_le_pow_right (by omega)).trans le_sup_right
    rw [pow_two, Matrix.mul_apply, Matrix.zero_apply, ← Ideal.mem_bot, ← z]
    exact sum_mem fun l _ => Ideal.mul_mem_mul (hK i l) (hK l j)
  obtain ⟨χ, hχ, hd, lim₀⟩ := exists_diag (O := O) le
  have hp : (p : Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) ∈ maximalIdeal _ := hd.p_mem
  let H : Subgroup F.G := (⨅ k, MonoidHom.ker (r k)) ⊓ MonoidHom.ker (diagRep χ)
  have : (⨅ k, MonoidHom.ker (r k)).Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
  have hH : QuotientIsVirtuallyProP p H := (virtProP_iInf r (fun k => (hr k).cont) hp (fun k => (Φ k).toRingHom) comp stp).inf
    (hd.cont.virtProP hp) (by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun k => (hr k).cont.isClosed_ker')
    hd.cont.isClosed_ker'
  have hI : inertiaOff F.G T.set ⊆ H := fun a ha => ⟨Subgroup.mem_iInf.2 fun k => (hr k).unr a ha, hd.unr a ha⟩
  obtain ⟨σ, D, u, hD⟩ := (Selmer.balanced_xi F.le T.isLevel).exists_model hH hI
  let d : ∀ k, (C ⧸ (J ⊔ I ^ (k + 1))) ⊗[X] Y := fun k =>
    ((r k).limMat (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (stages H) D).det
  have mem : ∀ k, ∃ e : C, inL k (Ideal.Quotient.mk _ e) = d k := fun k => by
    let L := (Algebra.TensorProduct.includeLeft :
      (C ⧸ (J ⊔ I ^ (k + 1))) →ₐ[Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)] (C ⧸ (J ⊔ I ^ (k + 1))) ⊗[X] Y).range
    obtain ⟨q, hq⟩ := limDet_mem (hr k).cont hp (stages H) D L (coeff_mem (hr k) L fun w hw φ hφ i => by
      rw [cp k w hw φ hφ, Polynomial.coeff_map]
      exact ⟨_, rfl⟩)
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨e, hq⟩
  choose e he using mem
  obtain ⟨dl, hdl⟩ := exists_lim_sup (I := I) (J := J) e fun k => by
    rw [← Ideal.Quotient.eq]
    refine inj k ?_
    rw [he k]
    have := limDet_map (hr (k + 1)).cont hp (Φ k) (stages H) D
    rw [show (r (k + 1)).map (Φ k).toRingHom = r k from DFunLike.ext _ _ (comp k)] at this
    show inL k (Ideal.Quotient.mk _ (e (k + 1))) = _
    rw [show d k = Φ k (d (k + 1)) from this, ← he (k + 1)]
    rfl
  obtain ⟨c₀, hc₀⟩ := lim₀ H (Fin σ) D u hD inf_le_right
  have red : dl - v (c₀ * ∏ i, ((Pt.univ O (S.Tor (n + 1) × T.LevelClassGroup)).pull (mulTw le.le i)).zp T.zeta) ∈ J ⊔ I := by
    rw [← hc₀]
    set θ := ((diagRep χ).limMat (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (stages H) D).det
    suffices d 0 = inL 0 (Ideal.Quotient.mk _ (v θ)) by
      have a := Ideal.Quotient.eq.1 (inj 0 ((he 0).trans this))
      have b := add_mem (hdl 0) a
      simpa using b
    let M := (S.eis O (n + 1)).map x
    have leM : M ≤ maximalIdeal X := Ideal.map_le_iff_le_comap.2 (h.seed.eis_le.trans_eq hxc.symm)
    have : Nontrivial (X ⧸ M) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' leM)
    have : IsLocalRing (X ⧸ M) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have hM : Th.IsPointOfSheet (x.map (Ideal.Quotient.mk M)) := P.on_map h.large hx
      (hx.near.map_finite (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective))
    let q₀ : X ⧸ M →+* C ⧸ (J ⊔ I ^ (0 + 1)) := Ideal.Quotient.lift M (algebraMap X _) fun a ha => by
      have := (Ideal.map_le_iff_le_comap (f := x) (K := RingHom.ker (algebraMap X (C ⧸ (J ⊔ I ^ (0 + 1)))))).2
        fun μ hμ => nil 0 ((pow_one (S.eis O (n + 1))).symm ▸ hμ)
      exact this ha
    let alg : Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup) →ₐ[Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)] (C ⧸ (J ⊔ I ^ (0 + 1))) ⊗[X] Y :=
      Algebra.ofId _ _
    have eq : ∀ a, (r 0 a).charpolyRev = ((diagRep χ).map alg.toRingHom a).charpolyRev :=
      charpolyRev_eq (hr 0) (hd.map alg) fun w hw φ hφ => by
        rw [cp 0 w hw φ hφ, MatRep.map_apply, Amitsur.charpolyRev_map, charpolyRev_diag]
        have e₁ := (P.atLevel h.large n).hecke_map x _ hx.near hM w (fun m => hw (le.le m))
        have e₂ := P.hecke_sums h.large hM (fun i μ hμ => Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mem_map_of_mem x (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i hμ)))) (fun m => hw (le.le m)) hφ
        rw [show (Th.hecke x (F.prime w)).map (algebraMap X (C ⧸ (J ⊔ I ^ (0 + 1)))) =
          ((Th.hecke x (F.prime w)).map (Ideal.Quotient.mk M)).map q₀ by rw [Polynomial.map_map]; rfl, ← e₁, e₂,
          Polynomial.map_prod, Polynomial.prod_comp, Polynomial.map_prod, Polynomial.map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        have ea : q₀ ((x.map (Ideal.Quotient.mk M)).chr (S.glob i (S.toCl φ)) : X ⧸ M) * algebraMap (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (C ⧸ (J ⊔ I ^ (0 + 1))) (uc T φ) =
            algebraMap (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (C ⧸ (J ⊔ I ^ (0 + 1))) (χ i φ) := by
          rw [Pt.coe_chr, show q₀ ((x.map (Ideal.Quotient.mk M)) (of O (S.glob i (S.toCl φ)))) =
            x.map (algebraMap X (C ⧸ (J ⊔ I ^ (0 + 1)))) (of O (S.glob i (S.toCl φ))) from rfl, ex, hχ]
          simp [Pt.fst, Pt.pull, uc, ← map_mul]
        simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        rw [← mul_assoc, ← Polynomial.C_mul, ← map_mul, ea]
        rfl
    show ((r 0).limMat (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (stages H) D).det = _
    rw [limDet_congr (hr 0).cont (hd.map alg).cont hp eq, limDet_map hd.cont hp alg]
    rfl
  obtain ⟨j, hj, i, hi, ji⟩ := Submodule.mem_sup.1 red
  refine ⟨dl - j, ⟨c₀, ?_⟩, ?_⟩
  · have : dl - j - v c₀ * ∏ i, (v.pull (mulTw le.le i)).zp T.zeta = i := by
      rw [map_mul, map_prod] at ji
      have e : ∏ l, v (((Pt.univ O (S.Tor (n + 1) × T.LevelClassGroup)).pull (mulTw le.le l)).zp T.zeta) =
          ∏ l, (v.pull (mulTw le.le l)).zp T.zeta := rfl
      rw [e] at ji
      linear_combination -ji
    exact this ▸ hi
  intro A _ _ R _ _ _ _ g Q hy hs hA flQ ab ρ hρ
  have kJ : J ≤ RingHom.ker g := hJ R g hy
  obtain ⟨k, hk⟩ := (ArtinAllFields.AdicCompletionLimits.nil_of_isArtinianRing (x := (v.map g).fst) hy.near.seed).nil
  have kI : J ⊔ I ^ (k + 1) ≤ RingHom.ker g := sup_le kJ ((Ideal.pow_le_pow_right k.le_succ).trans
    ((Ideal.map_pow v.fst _ k).ge.trans (Ideal.map_le_iff_le_comap.2 hk)))
  let gR : C ⧸ (J ⊔ I ^ (k + 1)) →+* R := Ideal.Quotient.lift _ g fun a ha => kI ha
  let _ : Algebra X R := (gR.comp (algebraMap X _)).toAlgebra
  let _ : Algebra (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) R := (v.map g).toAlgebra
  have : SMulCommClass X (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) R := ⟨fun a b c => by simp only [Algebra.smul_def, mul_left_comm]⟩
  have : SMulCommClass X A R := ⟨fun a b c => by simp only [Algebra.smul_def, mul_left_comm]⟩
  have exR : x.map (algebraMap X R) = (v.map g).fst := by
    have := congrArg (fun z : Pt O (S.Tor (n + 1)) (C ⧸ (J ⊔ I ^ (k + 1))) => z.map gR) (ex k)
    exact this
  let G : ((C ⧸ (J ⊔ I ^ (k + 1))) ⊗[X] Y) →ₐ[Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)] (R ⊗[X] Y) :=
    ⟨(Algebra.TensorProduct.map (⟨gR, fun _ => rfl⟩ : (C ⧸ (J ⊔ I ^ (k + 1))) →ₐ[X] R) (AlgHom.id X Y)).toRingHom, fun a => rfl⟩
  have lk : H ≤ MonoidHom.ker ((r k).map G.toRingHom) := fun a ha => by
    have : r k a = 1 := Subgroup.mem_iInf.1 ha.1 k
    rw [MonoidHom.mem_ker, MatRep.map_apply, this]; simp
  refine (congrArg (fun z => Ideal.span {z}) ?_).trans (spec_eq (R' := R ⊗[X] Y) hF h le (v.map g) Q hy hs hA flQ ab ρ hρ
    (fun μ => rfl) ((r k).map G.toRingHom) ((hr k).map G) ?_ lk hD (g (e k)) ?_)
  · have := kI (hdl k)
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
    rw [map_sub, show g j = 0 from kJ hj, sub_zero, this]
  · intro w hw φ hφ
    have e₁ := (P.atLevel h.large n).hecke_map x (algebraMap X R) hx.near (exR.symm ▸ hy) w (fun m => hw (le.le m))
    rw [exR] at e₁
    rw [MatRep.map_apply, Amitsur.charpolyRev_map, cp k w hw φ hφ, e₁, ← universalCharacter_apply₂, Polynomial.map_map]
    rw [show G.toRingHom.comp (inL k) = (algebraMap R (R ⊗[X] Y)).comp gR from RingHom.ext fun a => rfl,
      ← Polynomial.map_map, Polynomial.map_comp, Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    rfl
  · rw [limDet_map (hr k).cont hp G]
    show _ = G (d k)
    rw [← he k]
    rfl

theorem exists_selmer (hF : Th.Fills S n) (P : Th.ComplexesTheorems) (hC : Th.Carries S n) (h : IsChainPt 𝔰) :
    ∃ Ξ : S.BoundedMeasures 𝔰, IsSelmer Th Ξ := by
  classical
  have : 𝔰.IsPrime := h.seed.prime
  choose C iC v hv ov lift using fun T : F.Lev => BoundedMeasures.exists_pair 𝔰 T
  have noe : ∀ T, IsNoetherianRing (C T) := fun T => (hv T).noetherian
  choose c hred hspec using fun T (le : S.DeepLE T) => exists_val P hC h hF T le (v T) (ov T)
  obtain ⟨Ξ, hΞ⟩ := BoundedMeasures.exists_of_pair hv fun T => if le : S.DeepLE T then c T le else 0
  have val : ∀ T (le : S.DeepLE T) {R : Type} [CommRing R] (g : C T →+* R), S.Over 𝔰 ((v T).map g).fst →
      Ξ.val T ((v T).map g) = g (c T le) := fun T le R _ g hy => by
    rw [Ξ.val_map T (v T) g (ov T) hy, hΞ, dif_pos le]
  refine ⟨Ξ, h, fun T le => (hred T le).imp fun u hu R _ y hy => ?_, fun T le A _ _ R _ _ _ _ y Q hy hs hA fl ab ρ hρ => ?_⟩
  · obtain ⟨g, rfl⟩ := lift T R y hy
    rw [val T le g hy]
    have := Ideal.mem_map_of_mem g hu
    rw [Ideal.map_map, map_sub, map_mul, map_prod] at this
    exact this
  · obtain ⟨g, rfl⟩ := lift T R y (hy.near.over hs)
    rw [val T le g (hy.near.over hs)]
    exact hspec T le A g Q hy hs hA fl ab ρ hρ

end ArtinAllFields.EisensteinLadder.DeterminantLimits
