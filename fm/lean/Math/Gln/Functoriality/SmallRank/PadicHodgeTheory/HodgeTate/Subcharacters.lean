import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.SenCocharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CyclicCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.CMCompositum
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.NonScalarImage
section
open scoped TensorProduct Matrix Classical
open Finset PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.S
variable {p : ℕ} [Fact p.Prime]
theorem emb_rel' (j j' : Qb →+* Ql p) : ∃ g : G, ∀ x, j (g x) = j' x := by
  let _ : Algebra Qb (Ql p) := j.toAlgebra
  have : IsScalarTower ℚ Qb (Ql p) := IsScalarTower.of_algebraMap_eq fun x => by simp
  exact ⟨AlgHom.restrictNormal' j'.toRatAlgHom Qb, AlgHom.restrictNormal_commutes j'.toRatAlgHom Qb⟩
theorem exists_ext' (k : Fld) (τ : k →+* Ql p) : ∃ j : Qb →+* Ql p, ∀ a : k, j a = τ a := by
  let _ : Algebra k (Ql p) := τ.toAlgebra
  have : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let φ : Qb →ₐ[k] Ql p := IsAlgClosed.lift
  exact ⟨φ.toRingHom, fun x => φ.commutes x⟩
theorem res_conj {j j' : Qb →+* Ql p} {g : G} (h : ∀ x, j (g x) = j' x) (γ) : PadicHodge.res j' γ = g⁻¹ * PadicHodge.res j γ * g := by
  ext x
  apply j'.injective
  rw [res_spec, ← h, ← res_spec, ← h]; simp
theorem ht_spec (hL : T.HodgeTateDeRhamProperties p) {n} {k : Fld} {r : Rep n (Ql p)} (hr : IsHom (Gal k) r) (h : isHodgeTateAboveEll k r)
    {τ : k →+* Ql p} {j : Qb →+* Ql p} (hj : ∀ a : k, j a = τ a) : (ht k r τ).card = n ∧
      HasHT ((Gal k).comap (PadicHodge.res j)) (fun γ => r (PadicHodge.res j γ)) 1 (ht k r τ) := by
  obtain ⟨M, m1, m2⟩ := (h j).2 1
  have : HasHT ((Gal k).comap (PadicHodge.res j)) (fun γ => r (PadicHodge.res j γ)) 1 (ht k r τ) :=
    Classical.epsilon_spec (p := fun M => ∀ j : Qb →+* Ql p, (∀ a : k, j a = τ a) →
      HasHT ((Gal k).comap (PadicHodge.res j)) (fun γ => r (PadicHodge.res j γ)) 1 M) ⟨M, fun j' hj' => by
      obtain ⟨g, hg⟩ := emb_rel' j j'
      have gk : g ∈ Gal k := mem_Gal.2 fun x hx => j.injective (by rw [hg, hj ⟨x, hx⟩, hj' ⟨x, hx⟩])
      have mem : ∀ γ, PadicHodge.res j' γ ∈ Gal k → PadicHodge.res j γ ∈ Gal k := fun γ e => by
        simpa [res_conj hg, mul_assoc] using mul_mem (mul_mem gk e) (inv_mem gk)
      have r1 : r 1 = 1 := by simpa using hr 1 (one_mem _) 1 (one_mem _)
      refine (((hL.res n _ _ _ _ (r g⁻¹) 1 (h j').1.1 (fun γ e => by simpa using mem γ e) fun γ e => ?_).2.2.2.1
        (h j)).2 1 M).1 (by simpa using m2)
      rw [res_conj hg, hr _ (mul_mem (inv_mem gk) (mem γ e)) _ gk, hr _ (inv_mem gk) _ (mem γ e),
        inv_eq_of_mul_eq_one_right (show r g⁻¹ * r g = 1 by rw [← hr _ (inv_mem gk) _ gk, inv_mul_cancel, r1])]
      simp⟩ j hj
  exact ⟨by rw [show ht k r τ = M from Multiset.ext.2 fun i => (this i).trans (m2 i).symm, m1], this⟩
open SymmetricPowerDeduction in
theorem sen (hT : ∀ l [Fact l.Prime], T.Tate l) (hX : ∀ l [Fact l.Prime], T.Trans l)
    (hL : ∀ l [Fact l.Prime], T.HodgeTateDeRhamProperties l) {R : Rest} (hR : HodgeTateCompatible R) {ι K} (r r' : MatrixGaloisRep ι K) (v : TotallyRealFieldInfinitePlace K)
    (h1 : (world R).IsHT r) (h2 : (world R).IsHT r') :
    ∃ g g', HasPrimePowerEigenvalues g ((world R).HT r v) ∧ HasPrimePowerEigenvalues g' ((world R).HT r' v) ∧
      ∀ (U : Subgroup (GG K)), IsOpen (U : Set (GG K)) →
      ∀ p : MvPolynomial ((Fin r.n × Fin r.n) ⊕ (Fin r'.n × Fin r'.n)) ι.k,
        (∀ u ∈ U, p.eval (Sum.elim (fun x => r.ρ u x.1 x.2) fun x => r'.ρ u x.1 x.2) = 0) →
        p.eval (Sum.elim (fun x => g x.1 x.2) fun x => g' x.1 x.2) = 0 := by
  obtain ⟨ρ, a1, a2, a3⟩ := hR ι K r
  obtain ⟨ρ', b1, b2, b3⟩ := hR ι K r'
  obtain ⟨j, hj⟩ := exists_ext' K.K (ι.e.symm.toRingHom.comp v.embedding)
  have hom : ∀ {r : MatrixGaloisRep ι K} {ρ : Rep r.n (Ql ι.l)}, (∀ g : GG K, (ρ g).val = r.ρ g) → IsHom (CharactersWithLocalConditions.Gal K.K) ρ :=
    fun h a ha b hb => Units.ext (by
      rw [Units.val_mul, h ⟨a, ha⟩, h ⟨b, hb⟩, ← map_mul]; exact h ⟨_, mul_mem ha hb⟩)
  obtain ⟨c1, c2⟩ := ht_spec (hL ι.l) (hom a1) (a2 h1) hj
  obtain ⟨d1, d2⟩ := ht_spec (hL ι.l) (hom b1) (b2 h2) hj
  obtain ⟨A, B, a, A', B', a', e1, e2, e3, e4, e5⟩ := senL (hT ι.l) (hX ι.l) (a2 h1 j).1 (b2 h2 j).1 c2 c1 d2 d1
  refine ⟨_, _, ⟨A, B, a, e1, e2.trans (a3 v).symm, rfl⟩, ⟨A', B', a', e3, e4.trans (b3 v).symm, rfl⟩,
    fun U hU q hq => e5 ((U.map (GG K).subtype).comap (PadicHodge.res j)) ?_ q ?_⟩
  · have := K.fd
    exact ((isOpen_Gal K.K).isOpenMap_subtype_val _ hU).preimage ((hX ι.l).inj j).2.1
  · rintro u ⟨w, hw, e⟩ -
    have e : PadicHodge.res j u = w := e.symm
    simp only [e, a1, b1]
    exact hq w hw

variable (hT : T.Tate p)
include hT
theorem ht_sub {n} {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsHodgeTateLocal H ρ) {χ : LRep p 1} (hχ : IsRepL H χ)
    {v : Fin n → Qp p} (hv : v ≠ 0) (e : ∀ g ∈ H, (ρ g).val *ᵥ v = (χ g).val 0 0 • v) : IsHodgeTateLocal H χ := by
  refine ⟨hχ, fun δ => ?_⟩
  have ho := h.1.1
  have e0 : ∀ (g : Γ p) (i : ℤ), io ((epsL g ^ i : (Qp p)ˣ) : Qp p) ≠ 0 := fun g i =>
    (map_ne_zero _).2 (Units.ne_zero _)
  have x0 : ∀ g, io (δ⁻¹ ((χ g).val 0 0)) ≠ 0 := fun g => by
    simpa using (χ g).det_ne_zero
  obtain ⟨M, m1, m2⟩ := h.2 δ
  obtain ⟨a, x, -, h2, li⟩ := ht_core hT ho m2 m1
  obtain ⟨H', o', le, ey⟩ := nu_eig ho a x h2
  let v' : Fin n → ℂ_[p] := fun l => io (δ⁻¹ (v l))
  let K := H' ⊓ ⨅ l, MulAction.stabilizer (Γ p) (δ⁻¹ (v l))
  have oK : IsOpen (K : Set (Γ p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]; exact o'.inter (isOpen_iInter_of_finite fun _ => open_stab _)
  obtain ⟨i, z, z1, z2⟩ : ∃ i, ∃ z ∈ HodgeTateSpace H χ δ i, z ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      ((li.span_eq_top_of_card_eq_finrank' (by simp)).ge (Submodule.mem_top (x := v')))
    have := mr (ι := Option (Fin n)) (fun o => o.elim v' fun j l => nu δ⁻¹ (x j l)) K
      (fun g => AddMonoidHom.mk' (fun v => (ρ g).val.map (fun z => io (δ⁻¹ z)) *ᵥ fun l => σC g (v l)) fun v w => by
        rw [← Matrix.mulVec_add]; congr 1; ext; simp)
      (fun g _ c v => by simp only [AddMonoidHom.mk'_apply, ← Matrix.mulVec_smul]; congr 1; ext; simp)
      (fun g o => o.elim (io (δ⁻¹ ((χ g).val 0 0))) fun j => (io ((epsL g ^ a j : (Qp p)ˣ) : Qp p))⁻¹)
      (fun g o => by cases o; exacts [x0 g, inv_ne_zero (e0 _ _)])
      (fun g hg o => by
        rcases o with _ | j
        · ext l
          have := congrArg (fun z => io (δ⁻¹ z)) (congrFun (e g (le hg.1)) l)
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul] at this
          simp only [AddMonoidHom.mk'_apply, Option.elim, Matrix.mulVec, dotProduct, v', galois_action_embedding_comm, Matrix.map_apply,
            fun l => show g (δ⁻¹ (v l)) = δ⁻¹ (v l) from Subgroup.mem_iInf.1 hg.2 l]
          exact this
        · exact (eq_inv_smul_iff₀ (e0 _ _)).2 (ey g hg.1 j))
      (LinearMap.ker (LinearMap.proj none)) (fun c a₀ _ k2 k3 => by
        rw [Fintype.sum_option] at k2
        simp only [Option.elim] at k2
        by_contra k4
        obtain ⟨j₁, k5⟩ : ∃ j, c (some j) ≠ 0 := by
          by_contra k5
          push Not at k5
          simp only [k5, zero_smul, sum_const_zero, add_zero, smul_eq_zero] at k2
          exact hv (funext fun l => by simpa [v'] using congrFun (k2.resolve_left k4) l)
        obtain ⟨d, hd⟩ := pure hT oK a (fun j => c (some j) / c (some j₁)) (a j₁) fun g hg j => by
          have q1 := k3 g hg (some j)
          have q2 := k3 g hg (some j₁)
          simp only [Option.elim] at q1 q2
          have q3 : σC g (c (some j₁)) ≠ 0 := (map_ne_zero _).2 k5
          rw [map_div₀, div_mul_eq_mul_div, q1, div_mul_eq_mul_div, div_eq_div_iff q3 k5]
          linear_combination (-c (some j)) * q2
        have w1 : ∑ j, δ (d j) • x j ∈ HodgeTateSpace H ρ δ (a j₁) := Submodule.sum_mem _ fun j _ => by
          by_cases q : a j = a j₁
          · exact Submodule.smul_mem _ _ (q ▸ h2 j)
          · simp [(hd j).2 q]
        set w := ∑ j, δ (d j) • x j with hw
        have w2 : ∀ l, nu δ⁻¹ (w l) = -(c none / c (some j₁)) * v' l := fun l => by
          have := congrFun k2 l
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
          simp only [hw, Finset.sum_apply, Pi.smul_apply, map_sum, nu_smul, AlgEquiv.aut_inv,
            AlgEquiv.symm_apply_apply, ← (hd _).1, div_mul_eq_mul_div, ← sum_div]
          rw [AlgEquiv.aut_inv] at this
          field_simp
          linear_combination this
        obtain ⟨l₀, hl⟩ := Function.ne_iff.1 hv
        replace hl : v l₀ ≠ 0 := hl
        have w3 : ∀ l, w l = v l • (v l₀)⁻¹ • w l₀ := fun l => by
          rw [smul_comm, eq_inv_smul_iff₀ hl, ← sub_eq_zero]
          refine nu_inj hT fun γ => ?_
          rw [map_sub, nu_smul, nu_smul]
          by_cases hγ : γ * δ ∈ H
          · have q : ∀ l, nu γ (w l) = io (γ ((epsL (γ * δ) ^ a j₁ : (Qp p)ˣ) : Qp p)) *
                σC (γ * δ) (-(c none / c (some j₁))) * io (γ ((χ (γ * δ)).val 0 0 * v l)) := fun l => by
              rw [nu_act w1 hγ γ l, mul_assoc, show (χ (γ * δ)).val 0 0 * v l = _ from (congrFun (e _ hγ) l).symm]
              simp only [mul_inv_rev, inv_mul_cancel_right, w2, map_mul, v', galois_action_embedding_comm, Matrix.mulVec, dotProduct,
                map_sum, mul_sum, smul_eq_mul]
              refine sum_congr rfl fun m _ => ?_
              simp; left; ring
            simp only [q, map_mul]; ring
          · simp [nu_off ho w1 hγ]
        refine (?_ : (fun _ : Fin 1 => (v l₀)⁻¹ • w l₀) ≠ 0) (hc (a j₁) _ ⟨fun g hg => funext fun u => ?_,
          fun b hb u => ?_⟩)
        · intro q
          have := w2 l₀
          rw [w3, show (v l₀)⁻¹ • w l₀ = 0 from congrFun q 0, smul_zero, map_zero, eq_comm] at this
          simpa [v', hl, k5, show c none ≠ 0 from k4] using this
        · have := congrFun (w1.1 g hg) l₀
          have q := congrFun (e g hg) l₀
          generalize (v l₀)⁻¹ • w l₀ = z at w3
          simp only [w3, Pi.smul_apply, Matrix.mulVec, dotProduct, map_smul, Matrix.map_apply, ← Algebra.smul_def,
            smul_smul, ← sum_smul, smul_eq_mul, Fin.sum_univ_one] at this q ⊢
          rw [q] at this
          refine smul_right_injective _ hl ?_
          simp only [smul_smul, Subsingleton.elim u 0]
          rw [← this]; congr 1; ring
        · rw [smul_comm, w1.2 b hb, mul_smul_comm])
      (fun o => o.elim (-1) c) (by rw [Fintype.sum_option]; simp [hc'])
    simp at this
  have two : ∀ i i', ∀ z ∈ HodgeTateSpace H χ δ i, ∀ z' ∈ HodgeTateSpace H χ δ i', z ≠ 0 → z' ≠ 0 → i' = i ∧ ∃ d : Qp p, ∀ l,
      nu δ⁻¹ (z' l) = nu δ⁻¹ ((d • z) l) := fun i i' z h1 z' h1' n1 n2 => by
    obtain ⟨U, u1, -, u2⟩ := nu_eig ho (ρ := χ) (δ := δ) ![i, i'] ![z, z'] (by simp [Fin.forall_fin_two, h1, h1'])
    have y0 : ∀ {i z}, z ∈ HodgeTateSpace H χ δ i → z ≠ 0 → nu δ⁻¹ (z 0) ≠ 0 := fun h1 n1 e =>
      n1 (mu_inj hT ho h1 fun l => Subsingleton.elim 0 l ▸ e)
    obtain ⟨d, hd⟩ := pure hT u1 (fun _ : Unit => i) (fun _ => nu δ⁻¹ (z' 0) / nu δ⁻¹ (z 0)) i'
      fun g hg _ => by
        have q1 := congrFun (u2 g hg 0) 0
        have q2 := congrFun (u2 g hg 1) 0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one, Matrix.map_apply, smul_eq_mul] at q1 q2
        have q3 : σC g (nu δ⁻¹ (z 0)) ≠ 0 := (map_ne_zero _).2 (y0 h1 n1)
        have q4 := e0 g i
        have q5 := e0 g i'
        have q6 := x0 g
        rw [map_div₀]
        conv_rhs => rw [← q1, ← q2]
        field_simp
    refine ⟨by_contra fun q => ?_, δ (d ()), fun l => ?_⟩
    · have := (hd ()).1
      rw [(hd ()).2 (Ne.symm q), map_zero] at this
      exact div_ne_zero (y0 h1' n2) (y0 h1 n1) this
    · rw [Subsingleton.elim l 0, Pi.smul_apply, nu_smul, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply, ← (hd ()).1,
        ← AlgEquiv.aut_inv, div_mul_cancel₀ _ (y0 h1 n1)]
  refine ⟨{i}, rfl, fun i' => ?_⟩
  have fr : Module.Free (Qp p) (HodgeTateSpace H χ δ i') := Module.Free.of_divisionRing _ _
  by_cases q : i' = i
  · subst q
    rw [Multiset.count_singleton_self, eq_comm]
    refine (finrank_eq_one_iff_of_nonzero' (⟨z, z1⟩ : HodgeTateSpace H χ δ i') fun e => z2 (congrArg Subtype.val e)).2
      fun z' => ?_
    by_cases n2 : z'.1 = 0
    · exact ⟨0, Subtype.ext (by simp [n2])⟩
    obtain ⟨-, d, hd⟩ := two _ _ z z1 _ z'.2 z2 n2
    refine ⟨d, Subtype.ext (sub_eq_zero.1 (mu_inj hT ho (Submodule.sub_mem _ (Submodule.smul_mem _ d z1) z'.2)
      fun l => ?_))⟩
    rw [Pi.sub_apply, map_sub, hd]; exact sub_self _
  · rw [Multiset.count_eq_zero.2 (by simpa using q), eq_comm, show HodgeTateSpace H χ δ i' = ⊥ from
      (Submodule.eq_bot_iff _).2 fun z' h => by_contra fun n2 => q (two _ _ z z1 _ h z2 n2).1, finrank_bot]
end WeilDeligneTheory.S
end
end
section
open scoped Matrix Classical Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {k k' : Fld} {P : Ideal Zb} {H : Subgroup G}

theorem isRep_rankOne_iff_isWeilCharacter {a : G → (Ol l)ˣ} : IsRep H (r1 a) ↔ TensorProductLifting.IsCh H a := by
  rw [isRep_diagonalCharacters_iff]; exact ⟨fun h => h 0, fun h _ => h⟩
def integralCyclotomicCharacter₂ (l : ℕ) [Fact l.Prime] : G →* (Ol l)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => (eps_res g).choose
      map_one' := Subtype.ext (by rw [(eps_res 1).choose_spec.1]; exact GaloisComparison.eps_one l)
      map_mul' := fun a b => Subtype.ext (by
        rw [MulMemClass.coe_mul, (eps_res _).choose_spec.1, (eps_res _).choose_spec.1,
          (eps_res _).choose_spec.1, GaloisComparison.eps_mul]) }
def uq (l : ℕ) [Fact l.Prime] : (Ol l)ˣ →* (Ql l)ˣ := Units.map (algebraMap (Ol l) (Ql l)).toMonoidHom
theorem coe_integralUnit_inclusion (x : (Ol l)ˣ) : (uq l x : Ql l) = ((x : Ol l) : Ql l) := rfl
theorem uq_injective : Function.Injective (uq l) := fun _ _ h =>
  Units.ext (Subtype.ext (congrArg Units.val h))
theorem coe_integralCyclotomicCharacter (g : G) : ((integralCyclotomicCharacter₂ l g : Ol l) : Ql l) = eps l g := (eps_res g).choose_spec.1
theorem isWeilCharacter_mul {a b : G → (Ol l)ˣ} (ha : TensorProductLifting.IsCh H a) (hb : TensorProductLifting.IsCh H b) : TensorProductLifting.IsCh H fun g => a g * b g :=
  ⟨fun x hx y hy => by simp only [ha.1 x hx y hy, hb.1 x hx y hy, mul_mul_mul_comm],
    (ha.2.mul hb.2).congr fun g _ => by simp⟩
theorem isWeilCharacter_zpow {a : G → (Ol l)ˣ} (ha : TensorProductLifting.IsCh H a) (e : ℤ) : TensorProductLifting.IsCh H fun g => a g ^ e :=
  ⟨fun x hx y hy => by simp only [ha.1 x hx y hy, mul_zpow],
    (ha.2.zpow₀ e fun g _ => .inl (uq l (a g)).ne_zero).congr fun g _ => by
      simp only [← coe_integralUnit_inclusion, map_zpow, Units.val_zpow_eq_zpow_val]⟩
theorem isWeilCharacter_inv {a : G → (Ol l)ˣ} (ha : TensorProductLifting.IsCh H a) : TensorProductLifting.IsCh H fun g => (a g)⁻¹ := by
  simpa using isWeilCharacter_zpow ha (-1)
theorem isWeilCharacter_integralCyclotomicCharacter : TensorProductLifting.IsCh H (integralCyclotomicCharacter₂ l) :=
  ⟨fun x _ y _ => map_mul _ x y, by simp only [coe_integralCyclotomicCharacter]; exact (GaloisComparison.eps_cont l).continuousOn⟩
theorem isWeilCharacter_conj {H' : Subgroup G} {a a' : G → (Ol l)ˣ} (ha : TensorProductLifting.IsCh H a) (s : G)
    (h : ∀ g ∈ H', s⁻¹ * g * s ∈ H) (e : ∀ g ∈ H', a' g = a (s⁻¹ * g * s)) : TensorProductLifting.IsCh H' a' :=
  ⟨fun x hx y hy => by
    rw [e x hx, e y hy, e _ (mul_mem hx hy), ← ha.1 _ (h x hx) _ (h y hy)]; congr 1; group,
    (ha.2.comp (f := fun g => s⁻¹ * g * s) (by fun_prop) h).congr fun g hg => by simp [e g hg]⟩
theorem hom_conj {a : G → (Ol l)ˣ} (ha : IsHom H a) {s g : G} (hs : s ∈ H) (hg : g ∈ H) :
    a (s⁻¹ * g * s) = a g := by
  rw [ha _ (mul_mem (inv_mem hs) hg) _ hs, ha _ (inv_mem hs) _ hg, ha.inv hs]; simp [mul_comm]

theorem max_smul (h : P.IsMaximal) (s : G) : (s • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
theorem pullback_diagonal_eq_diagonal {n} (j : Qb →+* Ql l) (ψ : Fin n → G → (Ol l)ˣ) :
    localPullbackRep j (TensorProductLifting.dg ψ) = dgL fun i γ => uq l (ψ i (PadicHodge.res j γ)) := by
  funext γ; ext a b
  simp [localPullbackRep, gen, dgL, diagonalCharacters_val₂, Matrix.diagonal_apply, coe_integralUnit_inclusion]; split_ifs <;> simp
theorem pullback_rankOne_val (j : Qb →+* Ql l) (a : G → (Ol l)ˣ) (γ) (x y) :
    (localPullbackRep j (r1 a) γ).val x y = (uq l (a (PadicHodge.res j γ)) : Ql l) := by
  rw [pullback_diagonal_eq_diagonal, Subsingleton.elim x y]; simp [dgL]

variable (hX : T.Trans l) (hL : T.HodgeTateDeRhamProperties l)
include hX hL
theorem crystalline_rankOne_of_diagonal {n} {ψ : Fin n → G → (Ol l)ˣ} (h : cris n l k P (TensorProductLifting.dg ψ)) (i) : cris 1 l k P (r1 (ψ i)) := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, isRep_rankOne_iff_isWeilCharacter.2 (isRep_diagonalCharacters_iff.1 h.1.2.2.2 i)⟩, fun j hj => ?_⟩
  have := h.2 j hj
  rw [pullback_diagonal_eq_diagonal] at this ⊢
  exact (hL.diag _ _ _ this.1.1).1.1 this i
theorem cris_const {n} {a : G → (Ol l)ˣ} (h : cris 1 l k P (r1 a)) : cris n l k P (TensorProductLifting.dg fun _ => a) := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, isRep_diagonalCharacters_iff.2 fun _ => isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2⟩, fun j hj => ?_⟩
  have := h.2 j hj
  rw [pullback_diagonal_eq_diagonal] at this ⊢
  exact (hL.diag _ _ _ this.1.1).1.2 fun _ => this
theorem cris_conj {a a' : G → (Ol l)ˣ} (h : cris 1 l k P (r1 a)) (s : G) (hk : FiniteDimensional ℚ k')
    (hs : ∀ g ∈ AutomorphyLiftingStatement.loc k' (s • P), s⁻¹ * g * s ∈ Gal k)
    (e : ∀ g ∈ AutomorphyLiftingStatement.loc k' (s • P), a' g = a (s⁻¹ * g * s)) : cris 1 l k' (s • P) (r1 a') := by
  have hs' : ∀ g ∈ AutomorphyLiftingStatement.loc k' (s • P), s⁻¹ * g * s ∈ AutomorphyLiftingStatement.loc k P := fun g hg =>
    ⟨mem_Dec_smul.1 hg.1, hs g hg⟩
  refine ⟨⟨hk, max_smul h.1.2.1 s, Same.nat (k := ⊥) ⟨s, Gal_bot s, rfl⟩ h.1.2.2.1,
    isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_conj (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2) s hs' e)⟩, fun j hj => ?_⟩
  let j' : Qb →+* Ql l := j.comp (s : Qb →+* Qb)
  have hj' : Ind j' P := fun x => by
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := s), hj]; rfl
  have r := S.res_conj (j := j) (j' := j') (g := s) fun _ => rfl
  refine (hL.res 1 _ _ _ _ 1 1 (hX.op _ j k' hj hk).1 (fun g hg => ?_) fun g hg => ?_).1 (h.2 j' hj')
  · simp only [inv_one, one_mul, mul_one, localGaloisComap, Subgroup.mem_comap, r]; exact hs' _ hg
  · ext x y
    simp only [inv_one, one_mul, mul_one, pullback_rankOne_val, r, e _ hg]
theorem cris_mul {a b : G → (Ol l)ˣ} (h : cris 1 l k P (r1 a)) (h' : cris 1 l k P (r1 b)) :
    cris 1 l k P (r1 fun g => a g * b g) := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_mul (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2) (isRep_rankOne_iff_isWeilCharacter.1 h'.1.2.2.2))⟩, fun j hj => ?_⟩
  refine (hL.tens 1 1 _ _ _ _ fun g _ => ?_).1 (h.2 j hj) (h'.2 j hj)
  ext x y
  simp [pullback_rankOne_val]
theorem cris_inv {a : G → (Ol l)ˣ} (h : cris 1 l k P (r1 a)) : cris 1 l k P (r1 fun g => (a g)⁻¹) := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_inv (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2))⟩, fun j hj => ?_⟩
  refine (hL.dual 1 _ _ _ fun g _ => ?_).1 (h.2 j hj)
  rw [pullback_diagonal_eq_diagonal, pullback_diagonal_eq_diagonal]
  ext x y
  simp [dgL, Subsingleton.elim x y]
theorem cris_tw {a : G → (Ol l)ˣ} (h : cris 1 l k P (r1 a)) (e : ℤ) :
    cris 1 l k P (r1 fun g => integralCyclotomicCharacter₂ l g ^ e * a g) := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_mul (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter e) (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2))⟩, fun j hj => ?_⟩
  refine (hL.twist 1 _ _ _ e fun g _ => ?_).1 (h.2 j hj)
  ext x y
  simp [pullback_rankOne_val, coe_integralUnit_inclusion, coe_integralCyclotomicCharacter, hX.eps]
theorem cris_unr {a : G → (Ol l)ˣ} (h : Loc l k P (r1 a)) (e : ∀ g ∈ LocalInertiaGroup k P, a g = 1) : cris 1 l k P (r1 a) := by
  refine ⟨h, fun j hj => (hL.unr 1 _ _ ((hX.rep 1 P j k _ hj h.1).1 h.2.2.2) fun g hg d => ?_).1⟩
  ext x y
  rw [pullback_rankOne_val, e _ ⟨(hX.ine P j g hj).2 d, hg.2⟩, Subsingleton.elim x y]; simp
theorem crystalline_of_eq_on_inertia {a b : G → (Ol l)ˣ} (h : cris 1 l k P (r1 b)) (ha : TensorProductLifting.IsCh (AutomorphyLiftingStatement.loc k P) a)
    (e : ∀ g ∈ LocalInertiaGroup k P, a g = b g) : cris 1 l k P (r1 a) := by
  have := cris_mul hX hL (cris_unr hX hL (a := fun g => a g * (b g)⁻¹) ⟨h.1.1, h.1.2.1, h.1.2.2.1,
    isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_mul ha (isWeilCharacter_inv (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2)))⟩ fun g hg => by simp [e g hg]) h
  simpa using this
end WeilDeligneTheory.A
end
end
