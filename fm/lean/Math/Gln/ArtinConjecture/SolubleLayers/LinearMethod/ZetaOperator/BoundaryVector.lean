import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.BoundaryVectorLocal
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.OverconvergentVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CentralCorrespondence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ Under auxiliaryObject₂)
open Z.K (cob)
open C.Rec (Pole M)
open Loc
open Fam (Source Coef)
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

section
variable {𝒦 : PField p} {V : Type} [AddCommGroup V] [Module ℂ_[p] V]

def spread (w : 𝒦ˣ →₀ ℂ_[p]) (Φ : GL (Fin N) 𝒦 → V) (x : GL (Fin N) 𝒦) : V := w.sum fun z c => c • Φ (GeneralLinearGroup.scalar _ z⁻¹ * x)

variable (N) in
def mass (w : 𝒦ˣ →₀ ℂ_[p]) (ϰ : Chars 𝒦ˣ ℂ_[p]) : ℂ_[p] :=
  w.sum fun z c => c * ϰ z * ((p : ℂ_[p]) ^ (-(Algebra.norm ℚ_[p] z.val).valuation)) ^ N.choose 2
end

namespace BoundaryVectorOperator
open Vec Vec.CoefficientExtension₂
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

theorem exists_place {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {W : Basic} {𝒱 : Weight W.N} (V : Vectors F 𝒱) (s O)
    {I : Type} [Fintype I] {Ψ : I → GL (Fin W.N) K → 𝒱.End K ℂ_[p]} (hΨ : ∀ i, IsCc (Ψ i) ∧ (Ψ i).support ⊆ Vec.cpt K W.N) (h𝒱 : 𝒱.IsBasic W)
    (S : Site K E) (η₀ : ℤ_[p]ˣ) (hS : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (E.ℓ (S.π u)).toAdd = ((η₀ : ℤ_[p]) : ℚ_[p]) * logNorm (u : K)) {ν : Chars Kˣ ℂ_[p]}
    (pro : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(ν u : ℂ_[p]) - 1‖ < 1) (C : Coef p) (hν : ∀ u, (ν u : ℂ_[p]) ∈ C.Br) :
    ∃ (m : ℕ) (g : _) (A : Fin m → Pole p (F.Idx W.N) → E.𝔸 C.Br), (∀ j, A j ∈ nulls _ _ E) ∧ E.Far fun n δ => ∀ ζ χ, χ = E.θ ζ n * δ →
      ∀ ψ, ψ = ν * χ.comp S.π → F.PosOn s 𝒱 ψ → Good s V O Ψ g n ψ fun j α => E.val C.Br.subtype (A j α) χ := by
  obtain ⟨G₀, _, _, _, E₀, S₀, U⟩ := exists_isUniv K
  obtain ⟨m, g, A, hA, val⟩ := exists_good s V O hΨ h𝒱 S₀
  obtain ⟨φ, ν₀, hφ, rg, T⟩ := exists_transfer 𝔈 U S η₀ hS pro
  obtain ⟨η, e⟩ : ∃ η : G₀ →* C.Brˣ, ∀ g, (η g).1.1 = ν₀ g :=
    ⟨(((Units.coeHom _).comp ν₀.toMonoidHom).codRestrict C.Br fun g => (rg g).elim fun u e => show (ν₀ g).1 ∈ _ from e ▸ hν u).toHomUnits, fun _ => rfl⟩
  choose a ha va using fun j => exists_affine C.isPoint_unramifiedCompositumRing hφ (Vec.inc.codRestrict C.Br fun z => C.Wr_le_unramifiedCompositumRing (mem_witt z)) rfl ν₀ η
    (fun g => C.exists_dv_Br.choose_spec.nonunit (by simpa [e] using Chars.norm_sub_one_lt (p := p) ν₀ g)) e (hA j)
  refine ⟨m, g, a, ha, ((T _ val).and (Multivectors.FarAux.far_all (eventually_all.2 va))).mono ?_⟩
  rintro n δ - ⟨h, va⟩ ζ _ rfl ψ e o
  obtain ⟨_, h⟩ := h ζ _ rfl ψ e o.isAlg
  simpa only [va] using h o

theorem exists_tensor (C : Coef p) {P J : Type} [Fintype P] [DecidableEq P] [Finite J] {β : P → Type} {m : P → ℕ}
    {A : ∀ v, Fin (m v) → Pole p (β v) → E.𝔸 C.Br} (h : ∀ v j, A v j ∈ nulls _ _ E) (x : J → (∀ v, Fin (m v)) → ℂ_[p]) (hx : ∀ j k, x j k ∈ C.Br) :
    ∃ (c : ℕ) (a : J → Pole p (Σ v, β v) → E.𝔸 C.Br), (∀ j, Bdry.Null c (a j)) ∧ ∀ᶠ χ in E.near ℂ_[p], ∀ j α,
      E.val C.Br.subtype (a j α) χ = ∑ k, x j k * ∏ v, E.val C.Br.subtype (A v (k v) (subPole (Sigma.mk v) α)) χ := by
  choose y hy val using fun k : ∀ v, Fin (m v) => exists_prod C.isPoint_unramifiedCompositumRing (fun (α : Pole p (Σ v, β v)) v => subPole (Sigma.mk v) α)
    (by rintro ⟨a, _⟩ ⟨b, _⟩ e; congr 1; exact funext fun i => congrArg (·.e i.2) (congrFun e i.1)) fun v => h v (k v)
  let r (j k) : C.Br := ⟨_, hx j k⟩
  obtain ⟨c, k⟩ := (eventually_all.2 fun j => ev_null (Submodule.sum_smul_mem _ (t := .univ) (r j) fun k _ => hy k)).exists
  refine ⟨c, _, fun j => (k j).1, ?_⟩
  filter_upwards [eventually_all.2 val, eventually_all.2 fun j => val_lin C.isPoint_unramifiedCompositumRing .univ (r j) hy] with χ a b j α
  exact (b j α).trans (by simp only [a, r, Subring.subtype_apply])

end BoundaryVectorOperator

theorem exists_boundary {B : Base p} [Fam.IsIso B] (𝔰 : Source B) (W : Basic) (hW : 0 < W.κ) {L : LimitField p} [B.Over L.toSubgroup] (S : Set (Place p))
    [Fact (IsLevel L.toSubgroup S)] (s : Bool) {ν : Fam.Ch L} (fix : Fam.IsFix ν) (C : Coef p) (hν : ∀ g, (ν g : ℂ_[p]) ∈ C.Br)
    (O : ∀ v : B.PrimesAboveP L, OpenSubgroup v.Kˣ) {I : B.PrimesAboveP L → Type} [∀ v, Fintype (I v)] {J : Type} [Finite J]
    (Ψ : ∀ v, I v → GL (Fin W.N) v.K → (𝔰.𝒱 W).End v.K ℂ_[p]) (hΨ : ∀ v i, IsCc (Ψ v i) ∧ (Ψ v i).support ⊆ Vec.cpt v.K W.N)
    (x : J → (∀ v, I v) → ℂ_[p]) (hx : ∀ j (k : ∀ v : B.PrimesAboveP L, GL (Fin W.N) v.K), ∑ i, x j i * ∏ v, Vec.coef (𝔰.𝒱 W) (Ψ v (i v)) (k v) ∈ C.Br) :
    ∃ (c : ℕ) (a : J → Pole p (Idx (fun v : B.PrimesAboveP L => 𝔰.F v.K) W.N) → (Fam.edge B L S).𝔸 C.Br), (∀ j, Bdry.Null c (a j)) ∧
      (Fam.edge B L S).Far fun n δ => ∀ z : Roots p ℂ_[p],
        let χ := (Fam.edge B L S).θ z n * δ
        (∀ v : B.PrimesAboveP L, (𝔰.F v.K).PosOn s (𝔰.𝒱 W) (B.comp v.emb (Fam.tw ν χ))) → ∃ w : ∀ v : B.PrimesAboveP L, v.Kˣ →₀ ℂ_[p],
          (∀ v ϰ, (∀ u ∈ O v, ϰ u = 1) → mass W.N (w v) ϰ * (𝔰.values W).u v.K s ϰ n (B.comp v.emb (Fam.tw ν χ)) = 1) ∧
          ∀ j α, (Fam.edge B L S).val C.Br.subtype (a j α) χ = ∑ i, x j i * ∏ v : B.PrimesAboveP L,
            Vec.tf (𝔰.F v.K) (𝔰.𝒱 W) s (B.comp v.emb (Fam.tw ν χ)) (spread (w v) (Ψ v (i v)))
              (subPole (fun i => (⟨v, i⟩ : Idx (fun v : B.PrimesAboveP L => 𝔰.F v.K) W.N)) α) := by
  classical
  have pro (v : B.PrimesAboveP L) (u : v.Kˣ) (m : ‖u.1‖ = 1) : ‖(B.comp v.emb ν u : ℂ_[p]) - 1‖ < 1 := fix.inertia.elim fun e h =>
    Fam.Scal.root_near (show (B.comp v.emb ν u : ℂ_[p]) ^ p ^ e = 1 from congrArg Units.val (h _ _ (Fam.Scal.loc_artin_mem_inertia B v.emb m)))
  choose m g A hA val using fun v : B.PrimesAboveP L => BoundaryVectorOperator.exists_place (𝔰.vec W v.K) s (O v) (hΨ v) (𝔰.basic W hW) (Fam.Scal.site B (toCl L.toSubgroup S) v.emb)
    (Units.map (Int.castRingHom ℤ_[p]).toMonoidHom (B.sign v.emb)) (fun u h => (Fam.Scal.ell_comp B _ _ u h).trans (by simp)) (pro v) C fun _ => hν _
  obtain ⟨c, a, ha, va⟩ := BoundaryVectorOperator.exists_tensor C hA _ fun j k => hx j fun v => g v (k v)
  refine ⟨c, a, ha, ((Edge.Far.all val).and (Multivectors.FarAux.far_all va)).mono ?_⟩
  rintro n δ - ⟨val, va⟩ z χ pos
  choose w w1 w2 using fun v : B.PrimesAboveP L => val v z χ rfl (B.comp v.emb (Fam.tw ν χ)) rfl (pos v)
  refine ⟨w, w1, fun j α => (va z j α).trans ?_⟩
  unfold spread
  simp only [w2, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem exists_pairing {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G) (C : Coef p) {J A : Type} [Finite J] {c : ℕ}
    {a : J → A → E.𝔸 C.Br} (h : ∀ j, Bdry.Null c (a j)) : ∃ c' m, ∃ U ∈ E.near ℂ_[p],
      ∀ (I : Type) [Fintype I] (j : I → J) (g : I → G) (x : I → A → C.Br), ∃ Θ : E.𝔸 C.Br, Θ.Over c' m ∧
        ∀ χ ∈ U, E.val C.Br.subtype Θ χ = ∑ i, χ (g i) * ∑' α, x i α * E.val C.Br.subtype (a (j i) α) χ := BoundaryVectorOperator.pairing C.isPoint_unramifiedCompositumRing fun j => ⟨c, h j⟩

theorem Frame.cor_spread {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ Qb} [NumberField K]
    [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] (X : Frame Q K 𝒦)
    {𝒱 : Weight N} (sum : ∑ i, 𝒱.wt i = 0) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ S} (std : (X.level 𝒱 hU ϰ).IsStd p S ϰ)
    {Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]} (h : ∀ a : FiniteAdelicGeneralLinear₂ K N, ∏ v, Φ v (a.map (X.π v)) = nebentypusIndicator U ϰ (part (tame p K)ᶜ a)) (w : ∀ v, (𝒦 v)ˣ →₀ ℂ_[p]) :
    IsCor (X.level 𝒱 hU ϰ) (X.level 𝒱 hU ϰ) (X.cor 𝒱 ϰ fun v => spread (w v) (Φ v)) ∧
    ∀ f z (ω : ∀ v, Chars (𝒦 v)ˣ ℂ_[p]), ArtinGalois.Z.HasWeights₂ f K (fun _ => 𝒱.wt) → IsCentral Q.ι f z →
      (∀ v u, (z (X.inc v u) : ℂ_[p]) = ω v u * ((∏ σ, embIn ℂ_[p] σ u.val) * (p : ℂ_[p]) ^ (-(Algebra.norm ℚ_[p] u.val).valuation)) ^ N.choose 2) →
      ∀ η, IsClass (X.level 𝒱 hU ϰ).IsCo (fun w => (eulerAt K f w).map Q.ι) η →
        Exact (X.level 𝒱 hU ϰ).IsCo (hecke U (X.cor 𝒱 ϰ fun v => spread (w v) (Φ v)) η - (∏ v, mass N (w v) (ω v)) • η) := by
  have e : (X.cor 𝒱 ϰ fun v => spread (w v) (Φ v)) =
      BoundaryVectorOperator.cenCor X 𝒱 ϰ (fun z : ∀ v, (w v).support => ∏ v, w v (z v)) fun z => BoundaryVectorOperator.ideleOfLocalUnits X fun v => z v := funext fun a => by
    simp only [Frame.cor, BoundaryVectorOperator.cenCor, BoundaryVectorOperator.nebentypusIndicator_central_idele_mul X ϰ (std.prod _) h, spread, Finsupp.sum, ← (w _).support.sum_coe_sort, Fintype.prod_sum, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm (nebentypusIndicator U ϰ _)]
  rw [e]
  refine ⟨BoundaryVectorOperator.isCor_cen X ϰ _ _, fun f z ω wt hz eq η cl => ?_⟩
  obtain ⟨z', hz', ex⟩ := X.exists_central wt
  obtain rfl := hz.unique hz'
  let r (v) (u : (𝒦 v)ˣ) : ℂ_[p] := w v u * (∏ σ, embIn ℂ_[p] σ u⁻¹.val) ^ N.choose 2
  have := BoundaryVectorOperator.exact_lin (fun z : ∀ v, (w v).support => ∏ v, r v (z v)) fun z => ex U hU ϰ std.smooth η cl (BoundaryVectorOperator.ideleOfLocalUnits X fun v => z v)
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul] at this
  refine (congrArg _ (congrArg₂ (fun a (b : ℂ_[p]) => a - b • η) (funext₂ fun s a => ?_) ?_)).mpr this
  · have k (z v) : X.π v (BoundaryVectorOperator.ideleOfLocalUnits X z)⁻¹.1 = (z v)⁻¹.1 := congrArg (·⁻¹.1) (BoundaryVectorOperator.map_ideleOfLocalUnits X z v)
    simp only [BoundaryVectorOperator.hecke_cen X ϰ _ _ cl.mem, BoundaryVectorOperator.rep_sc X sum, vecMul_smul, vecMul_one, smul_smul, k, Finset.sum_apply, Pi.smul_apply, r,
      Finset.prod_mul_distrib]
  simp only [mass, Finsupp.sum, ← (w _).support.sum_coe_sort, Fintype.prod_sum, BoundaryVectorOperator.ideleOfLocalUnits, map_prod, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
  have : ∏ σ, embIn ℂ_[p] σ (u v).1.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ _ => (map_ne_zero _).2 (Units.ne_zero _)
  simp only [eq, r, Units.val_inv_eq_inv_val, map_inv₀, Finset.prod_inv_distrib, mul_pow, inv_pow]
  field_simp

end ArtinSoluble.L.Op
