import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace StratumEmbeddingCup
variable {S 𝒢 T Γ : Type} [CommRing S] [Group 𝒢] [CommRing T] [Algebra S T] [Group Γ] {L : Level S 𝒢}
variable {Λ : Type} [CommRing Λ] [Algebra S Λ] {n : ℕ} [NeZero n] (Z : BocksteinRingData (Λ := Λ) L n) (a : L.Act T)
variable (ι : Γ →* 𝒢) {m : ℕ}

theorem d_val {N : Type} [AddCommGroup N] [Module S N] (c : (Fin m → Γ) → Fn a N) (γ : Fin (m + 1) → Γ) (g : 𝒢) :
    Fn.val (a := a) (N := N) ((inhomogeneousCochains.d (coef a N ι) m).hom c γ) g =
      (c fun i => γ i.succ).val ((ι (γ 0))⁻¹ * g) +
        ∑ j : Fin (m + 1), (-1 : S) ^ ((j : ℕ) + 1) • (c (Fin.contractNth j (· * ·) γ)).val g := by
  rw [inhomogeneousCochains.d_hom_apply]
  have h := map_sum (evalAt a N g) (fun j : Fin (m + 1) => (-1 : T) ^ ((j : ℕ) + 1) •
    c (Fin.contractNth j (· * ·) γ)) Finset.univ
  refine (congrArg₂ (· + ·) rfl h).trans ?_
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => sign_val a _ _ _)

theorem alg_id {J : Type} [Fintype J] (u Ft : S) (e' e j0 : ℕ) (h : u ^ e' = u ^ e * u ^ j0) (F w : J → S) :
    u ^ e' * Ft + ∑ j, w j • (u ^ e * F j) =
      u ^ e * ((u - 1) * ((∑ i ∈ Finset.range j0, u ^ i) * Ft) + (Ft + ∑ j, w j * F j)) := by
  have h2 := mul_geom_sum u j0
  have h3 : ∑ j, w j • (u ^ e * F j) = u ^ e * ∑ j, w j * F j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul]; ring
  rw [h3, h]
  linear_combination (-(u ^ e * Ft)) * h2

theorem r_step (e j0 : ℕ) (Ft Gm D : S) (hGm : Gm ∈ Z.S₀) (hG : algebraMap S Λ Gm = 0)
    (hk : algebraMap S Λ D = 0)
    (hD : D = (Z.u : S) ^ e * (((Z.u : S) - 1) * ((∑ i ∈ Finset.range j0, (Z.u : S) ^ i) * Ft) + Gm)) :
    Z.r ⟨D, hk⟩ = (j0 : Λ) * algebraMap S Λ Ft := by
  subst hD
  have hx1 : ((Z.u : S) - 1) * ((∑ i ∈ Finset.range j0, (Z.u : S) ^ i) * Ft) ∈
      RingHom.ker (algebraMap S Λ) := by
    rw [RingHom.mem_ker, map_mul, map_sub, Z.red, map_one, sub_self, zero_mul]
  have h : (⟨_, hk⟩ : RingHom.ker (algebraMap S Λ)) = ((Z.u : S) ^ e) • (⟨_, hx1⟩ + ⟨Gm, hG⟩) :=
    Subtype.ext rfl
  rw [h, map_smul, map_add, Z.r_u _ _ rfl, Z.r_0 ⟨Gm, hG⟩ hGm, add_zero, Algebra.smul_def, map_pow, Z.red,
    one_pow, one_mul, map_mul, map_sum]
  simp [Z.red]

theorem r_val (c : (Fin m → Γ) → Fn a Λ) (hc : (inhomogeneousCochains.d (coef a Λ ι) m).hom c = 0)
    (γ : Fin (m + 1) → Γ) (g : 𝒢)
    (hk : algebraMap S Λ (Fn.val (a := a) (N := S)
      ((inhomogeneousCochains.d (coef a S ι) m).hom (fun γ' => twistedCharacterLift Z a (c γ')) γ) g) = 0) :
    Z.r ⟨Fn.val (a := a) (N := S)
      ((inhomogeneousCochains.d (coef a S ι) m).hom (fun γ' => twistedCharacterLift Z a (c γ')) γ) g, hk⟩ =
      ((Z.ell ((ι (γ 0))⁻¹ * g) - Z.ell g).val : Λ) * (c fun i => γ i.succ).val ((ι (γ 0))⁻¹ * g) := by
  have h0 := d_val a ι c γ g
  rw [hc] at h0
  have hD := d_val a ι (fun γ' => twistedCharacterLift Z a (c γ')) γ g
  refine (r_step Z (Z.ell g).val (Z.ell ((ι (γ 0))⁻¹ * g) - Z.ell g).val
    (characterLift Z a (c fun i => γ i.succ) ((ι (γ 0))⁻¹ * g) : S)
    ((characterLift Z a (c fun i => γ i.succ) ((ι (γ 0))⁻¹ * g) : S) + ∑ j : Fin (m + 1), (-1 : S) ^ ((j : ℕ) + 1) *
      (characterLift Z a (c (Fin.contractNth j (· * ·) γ)) g : S)) _ ?_ ?_ hk ?_).trans ?_
  · exact add_mem (Subtype.property _) (sum_mem fun j _ => mul_mem (pow_mem (neg_mem (one_mem _)) _)
      (Subtype.property _))
  · have h1 : (0 : Λ) = (c fun i => γ i.succ).val ((ι (γ 0))⁻¹ * g) +
        ∑ j : Fin (m + 1), (-1 : S) ^ ((j : ℕ) + 1) • (c (Fin.contractNth j (· * ·) γ)).val g := h0
    rw [map_add, map_sum, algebraMap_characterLift, h1]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_mul, algebraMap_characterLift, Algebra.smul_def]
  · rw [hD]
    refine alg_id (Z.u : S) _ (Z.ell ((ι (γ 0))⁻¹ * g)).val (Z.ell g).val _ ?_
      (fun j : Fin (m + 1) => (characterLift Z a (c (Fin.contractNth j (· * ·) γ)) g : S))
      (fun j : Fin (m + 1) => (-1 : S) ^ ((j : ℕ) + 1))
    rw [← pow_val_add _ Z.pow, add_sub_cancel]
  · rw [algebraMap_characterLift]

theorem d_hom_iCocycles {A : Rep T Γ} (z : cocycles A m) :
    (inhomogeneousCochains.d A m).hom (iCocycles A m z) = 0 := by
  have := congr($(HomologicalComplex.iCycles_d (inhomogeneousCochains A) m (m + 1)).hom z)
  rw [inhomogeneousCochains.d_def] at this
  exact this

theorem ker_val (c : (Fin m → Γ) → Fn a Λ) (hc : (inhomogeneousCochains.d (coef a Λ ι) m).hom c = 0)
    (γ : Fin (m + 1) → Γ) (g : 𝒢) : algebraMap S Λ (Fn.val (a := a) (N := S)
      ((inhomogeneousCochains.d (coef a S ι) m).hom (fun γ' => twistedCharacterLift Z a (c γ')) γ) g) = 0 := by
  have h0 := d_val a ι c γ g
  rw [hc] at h0
  have h1 : (0 : Λ) = (c fun i => γ i.succ).val ((ι (γ 0))⁻¹ * g) +
      ∑ j : Fin (m + 1), (-1 : S) ^ ((j : ℕ) + 1) • (c (Fin.contractNth j (· * ·) γ)).val g := h0
  rw [d_val, map_add, map_sum, h1, algebraMap_twistedCharacterLift]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [smul_eq_mul, map_mul, algebraMap_twistedCharacterLift, Algebra.smul_def]

theorem r_delta (c : cocycles (coef a Λ ι) m) :
    ∃ y : cocycles (coef a Λ ι) (m + 1),
      π (coef a Λ ι) (m + 1) y = (groupCohomology.map (MonoidHom.id Γ) (fnHom a Z.r ι) (m + 1)).hom
        ((δ (sc_shortExact Z a ι) m (m + 1) rfl).hom (π (coef a Λ ι) m c)) ∧
      ∀ γ g, Fn.val (a := a) (N := Λ) ((iCocycles (coef a Λ ι) (m + 1) y : (Fin (m + 1) → Γ) → Fn a Λ) γ) g =
        ((Z.ell ((ι (γ 0))⁻¹ * g) - Z.ell g).val : Λ) *
          Fn.val (a := a) (N := Λ) ((iCocycles (coef a Λ ι) m c : (Fin m → Γ) → Fn a Λ) fun i => γ i.succ)
            ((ι (γ 0))⁻¹ * g) := by
  have hX := sc_shortExact Z a ι
  let cc : (Fin m → Γ) → Fn a Λ := iCocycles (coef a Λ ι) m c
  have hz : (inhomogeneousCochains.d (coef a Λ ι) m).hom cc = 0 := d_hom_iCocycles c
  let yt : (Fin m → Γ) → Fn a S := fun γ' => twistedCharacterLift Z a (cc γ')
  let x : (Fin (m + 1) → Γ) → Fn a (RingHom.ker (algebraMap S Λ)) := fun γ =>
    fnKer a ((inhomogeneousCochains.d (coef a S ι) m).hom yt γ) (ker_val Z a ι cc hz γ)
  have hx : (fnSeq Λ a ι).f.hom ∘ x = (inhomogeneousCochains (fnSeq Λ a ι).X₂).d m (m + 1) yt := by
    rw [inhomogeneousCochains.d_def]
    rfl
  have hz' : (inhomogeneousCochains (fnSeq Λ a ι).X₃).d m (m + 1) cc = 0 := by
    rw [inhomogeneousCochains.d_def]
    exact hz
  have hδ := δ_apply hX rfl cc hz' yt (by
    funext γ
    exact Fn.ext (a := a) (N := Λ) (algebraMap_twistedCharacterLift Z a (cc γ))) x hx
  have hcc : cocyclesMk cc (by simpa [CochainComplex.of.d] using! hz') = c :=
    (ModuleCat.mono_iff_injective (iCocycles (coef a Λ ι) m)).1 inferInstance (iCocycles_mk _ _)
  rw [hcc] at hδ
  refine ⟨(cocyclesMap (MonoidHom.id Γ) (fnHom a Z.r ι) (m + 1)).hom (cocyclesMkOfCompEqD hX hx), ?_, fun γ g => ?_⟩
  · rw [hδ]
    exact congr($(π_map (MonoidHom.id Γ) (fnHom a Z.r ι) (m + 1)).hom (cocyclesMkOfCompEqD hX hx)).symm
  · have h1 := congr($(HomologicalComplex.cyclesMap_i (cochainsMap (MonoidHom.id Γ) (fnHom a Z.r ι)) (m + 1)).hom
      (cocyclesMkOfCompEqD hX hx))
    have h3 : iCocycles (fnSeq Λ a ι).X₁ (m + 1) (cocyclesMkOfCompEqD hX hx) = x := iCocycles_mk _ _
    have h4 : (iCocycles (coef a Λ ι) (m + 1) ((cocyclesMap (MonoidHom.id Γ) (fnHom a Z.r ι) (m + 1)).hom
        (cocyclesMkOfCompEqD hX hx)) : (Fin (m + 1) → Γ) → Fn a Λ) = fun γ' => fnMap a Z.r (x γ') :=
      h1.trans (congrArg (fun (w : (Fin (m + 1) → Γ) → Fn a (RingHom.ker (algebraMap S Λ))) γ' => fnMap a Z.r (w γ')) h3)
    refine (congrArg (fun f : (Fin (m + 1) → Γ) → Fn a Λ => Fn.val (a := a) (N := Λ) (f γ) g) h4).trans ?_
    exact r_val Z a ι cc hz γ g (ker_val Z a ι cc hz γ g)

end StratumEmbeddingCup
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CupProductInjectivity₂
section fn
variable {S T Λ 𝒢 Γ : Type} [CommRing S] [CommRing T] [CommRing Λ] [Algebra S Λ] [Algebra S T] [Group 𝒢]
  [Group Γ] {L : Level S 𝒢}
theorem transl_sum {N : Type} [AddCommGroup N] [Module S N] (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (y : 𝒢) :
    transl N t f y = ∑ h ∈ t.coeff.support, t.coeff h • f (y * h) := by
  rw [transl, MonoidAlgebra.lift_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply]
  rfl
theorem transl_mapDomain {N Pa : Type} [AddCommGroup N] [Module S N] [Group Pa] (pr : Pa →* 𝒢)
    (u : MonoidAlgebra S Pa) (f : 𝒢 → N) (g : Pa) :
    transl N (MonoidAlgebra.mapDomain pr u) f (pr g) = transl N u (fun g' => f (pr g')) g := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [MonoidAlgebra.mapDomain_add, hs, ht]
  | single h c => simp [MonoidAlgebra.mapDomain_single, transl_single]
theorem transl_mul_inv (u : MonoidAlgebra S 𝒢) (A B : 𝒢 → Λ)
    (h : ∀ x ∈ u.coeff.support, ∀ g, A (g * x) = A g) (g : 𝒢) :
    transl Λ u (fun g => A g * B g) g = A g * transl Λ u B g := by
  rw [transl_sum, transl_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h x hx]
  exact (mul_smul_comm (u.coeff x) (A g) (B (g * x))).symm
def evalAt (a : L.Act T) (g : 𝒢) : Fn a Λ →+ Λ where
  toFun f := f.val g
  map_zero' := rfl
  map_add' _ _ := rfl
theorem negpow_val (a : L.Act T) (n : ℕ) (f : Fn a Λ) (g : 𝒢) :
    Fn.val ((-1 : T) ^ n • f) g = (-1) ^ n * f.val g := by
  rcases Nat.even_or_odd n with h | h
  · simp [h.neg_one_pow]
  · simp only [h.neg_one_pow, neg_smul, one_smul, neg_mul, one_mul]
    rfl
theorem d_val (a : L.Act T) (ι : Γ →* 𝒢) (n : ℕ) (f : (Fin n → Γ) → Fn a Λ) (γ : Fin (n + 1) → Γ) (g : 𝒢) :
    Fn.val (a := a) (N := Λ) ((inhomogeneousCochains.d (coef a Λ ι) n).hom f γ) g =
      dF ι n (fun γ' => Fn.val (f γ')) γ g := by
  rw [inhomogeneousCochains.d_hom_apply]
  change evalAt a g (_ + _) = _
  rw [map_add, map_sum]
  unfold dF
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact negpow_val a _ _ g
end fn
section data
variable {S Λ V ΓP ΓM Pa Ma : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [AddCommGroup V] [Module Λ V]
  [Group ΓP] [Group ΓM] [Group Pa] [Group Ma]
structure CupData (ιP : ΓP →* Pa) (ιM : ΓM →* Ma) (LP : Level S Pa) (LM : Level S Ma) (V : Type) [AddCommGroup V]
    [Module Λ V] (b : ℕ) where
  ρ : Representation Λ LM.K V
  ξ : LM.K →* Λˣ
  φ : MultilinearMap Λ (fun _ : Fin b => V) Λ
  eqv : ∀ r v, φ (fun j => ρ r (v j)) = (ξ r : Λ) * φ v
  pr : Pa →* Ma
  prq : ΓP →* ΓM
  cupProjectionRational : ∀ γ, pr (ιP γ) = ιM (prq γ)
  prK : ∀ k ∈ LP.K, pr k ∈ LM.K
  chr : ∀ k : LP.K, algebraMap S Λ (LP.χ k) * ξ ⟨pr k, prK k k.2⟩ = algebraMap S Λ (LM.χ ⟨pr k, prK k k.2⟩)
  y : Pa → V
  yK : ∀ g g' (k : LP.K), ρ ⟨pr k, prK k k.2⟩ (y (g * k) - y (g' * k)) = y g - y g'
variable {ιP : ΓP →* Pa} {ιM : ΓM →* Ma} {LP : Level S Pa} {LM : Level S Ma} {b : ℕ}
def dataOf {B : Blocks Λ V LM.K b} (X : Strat ιP ιM LP LM B) : CupData (Λ := Λ) ιP ιM LP LM V b :=
  ⟨B.ρ, B.ξ, B.φ, B.eqv, X.pr, X.prq, X.stratumProjectionRational, X.prK, X.chr, X.y, X.yK⟩
def CupData.cup (D : CupData (Λ := Λ) ιP ιM LP LM V b) {q : ℕ} (z : (Fin q → ΓM) → Ma → Λ)
    (γ : Fin (b + q) → ΓP) (g : Pa) : Λ := multilinearCupCochain ιP D.prq D.pr D.y D.φ z γ g
theorem dataOf_cup {B : Blocks Λ V LM.K b} (X : Strat ιP ιM LP LM B) {q : ℕ} (z : (Fin q → ΓM) → Ma → Λ) :
    (dataOf X).cup z = X.cup z := rfl
theorem CupData.cup_mem (D : CupData (Λ := Λ) ιP ιM LP LM V b) {q : ℕ} (z : (Fin q → ΓM) → Ma → Λ)
    (hz : ∀ γ, z γ ∈ LM.sub Λ) (γ : Fin (b + q) → ΓP) : D.cup z γ ∈ LP.sub Λ := by
  intro k g
  let r : LM.K := ⟨D.pr k, D.prK k k.2⟩
  have hφ : D.φ (fun j : Fin b => D.y ((ιP (headProd γ (j + 1)))⁻¹ * g) - D.y ((ιP (headProd γ j))⁻¹ * g)) =
      (D.ξ r : Λ) * D.φ (fun j : Fin b => D.y ((ιP (headProd γ (j + 1)))⁻¹ * (g * k)) -
        D.y ((ιP (headProd γ j))⁻¹ * (g * k))) := by
    rw [← D.eqv]
    refine congrArg D.φ (funext fun j => ?_)
    rw [← mul_assoc, ← mul_assoc]
    exact (D.yK _ _ k).symm
  have hz' : ∀ v w, z v (D.pr (w * (g * k))) =
      (algebraMap S Λ (LP.χ k) * D.ξ r) * z v (D.pr (w * g)) := fun v w => by
    have := hz v r (D.pr (w * g))
    rw [Algebra.smul_def] at this
    rw [D.chr k, ← mul_assoc, map_mul]
    exact this
  show multilinearCupCochain ιP D.prq D.pr D.y D.φ z γ (g * k) = (LP.χ k).val • multilinearCupCochain ιP D.prq D.pr D.y D.φ z γ g
  unfold multilinearCupCochain
  rw [hφ, hz', Algebra.smul_def]
  ring
variable {T : Type} [CommRing T] [Algebra S T] (D : CupData (Λ := Λ) ιP ιM LP LM V b) (aP : LP.Act T) (aM : LM.Act T)
def CupData.cupCochain {q : ℕ} (z : (Fin q → ΓM) → Fn aM Λ) (γ : Fin (b + q) → ΓP) : Fn aP Λ :=
  ⟨D.cup (fun γ' => Fn.val (z γ')) γ, D.cup_mem _ (fun γ' => (z γ').2) γ⟩
theorem CupData.cupCochain_val {q : ℕ} (z : (Fin q → ΓM) → Fn aM Λ) (γ : Fin (b + q) → ΓP) (g : Pa) :
    Fn.val (D.cupCochain aP aM z γ) g = D.cup (fun γ' => Fn.val (z γ')) γ g := rfl
theorem CupData.cup_smul (h1 : ∀ t, aM.op t - MonoidAlgebra.mapDomain D.pr (aP.op t) ∈ LM.ideal)
    (h2 : ∀ t, ∀ h ∈ (aP.op t).coeff.support, ∀ g, D.y (g * h) = D.y g) {q : ℕ} (t : T)
    (z : (Fin q → ΓM) → Fn aM Λ) (γ : Fin (b + q) → ΓP) (g : Pa) :
    D.cup (fun γ' => Fn.val (t • z γ')) γ g =
      transl Λ (aP.op t) (D.cup (fun γ' => Fn.val (z γ')) γ) g := by
  unfold CupData.cup multilinearCupCochain
  rw [transl_mul_inv (aP.op t)
    (fun g => D.φ (fun j : Fin b => D.y ((ιP (headProd γ (j + 1)))⁻¹ * g) - D.y ((ιP (headProd γ j))⁻¹ * g)))
    (fun g => Fn.val (z fun i => D.prq (γ (Fin.natAdd b i))) (D.pr ((ιP (headProd γ b))⁻¹ * g)))]
  · congr 1
    beta_reduce
    rw [Fn.smul_val, Level.Act.congr Λ (h1 t) (f := Fn.val (z fun i => D.prq (γ (Fin.natAdd b i)))) (z _).2,
      transl_mapDomain]
    have := transl_left Λ (aP.op t) (fun g' => Fn.val (z fun i => D.prq (γ (Fin.natAdd b i))) (D.pr g'))
      (ιP (headProd γ b))⁻¹ g
    exact this.symm
  · intro x hx g'
    refine congrArg D.φ (funext fun j => ?_)
    rw [← mul_assoc, ← mul_assoc, h2 t x hx, h2 t x hx]
def CupData.cupCochainLinear (h1 : ∀ t, aM.op t - MonoidAlgebra.mapDomain D.pr (aP.op t) ∈ LM.ideal)
    (h2 : ∀ t, ∀ h ∈ (aP.op t).coeff.support, ∀ g, D.y (g * h) = D.y g) (q : ℕ) :
    ((Fin q → ΓM) → Fn aM Λ) →ₗ[T] ((Fin (b + q) → ΓP) → Fn aP Λ) where
  toFun z := D.cupCochain aP aM z
  map_add' z w := by
    funext γ
    refine Fn.ext fun g => ?_
    change Fn.val (D.cupCochain aP aM (z + w) γ) g = Fn.val (D.cupCochain aP aM z γ) g + Fn.val (D.cupCochain aP aM w γ) g
    simp only [CupData.cupCochain_val, CupData.cup, multilinearCupCochain]
    rw [← mul_add]
    rfl
  map_smul' t z := by
    funext γ
    refine Fn.ext fun g => ?_
    exact D.cup_smul aP aM h1 h2 t z γ g
theorem CupData.d_cupCochain {q : ℕ} (z : (Fin q → ΓM) → Fn aM Λ) (γ : Fin (b + q + 1) → ΓP) (g : Pa) :
    Fn.val (a := aP) (N := Λ) ((inhomogeneousCochains.d (coef aP Λ ιP) (b + q)).hom (D.cupCochain aP aM z) γ) g =
      (-1) ^ b * D.cup (q := q + 1)
        (fun γ' => Fn.val (a := aM) (N := Λ) ((inhomogeneousCochains.d (coef aM Λ ιM) q).hom z γ')) γ g := by
  rw [d_val]
  have e : (fun γ' => Fn.val (a := aM) (N := Λ) ((inhomogeneousCochains.d (coef aM Λ ιM) q).hom z γ')) =
      dF ιM q (fun γ' => Fn.val (z γ')) := by
    funext γ' m
    exact d_val aM ιM q z γ' m
  rw [e]
  exact cup_d ιP ιM D.prq D.pr D.y D.φ D.cupProjectionRational (fun γ' => Fn.val (z γ')) γ g
theorem CupData.cup_of_zero {q : ℕ} (z : (Fin q → ΓM) → Ma → Λ) (hz : ∀ γ m, z γ m = 0)
    (γ : Fin (b + q) → ΓP) (g : Pa) : D.cup z γ g = 0 := by
  unfold CupData.cup multilinearCupCochain
  rw [hz, mul_zero]
theorem CupData.cupCochain_zero {q : ℕ} : D.cupCochain aP aM (q := q) 0 = 0 := by
  funext γ
  refine Fn.ext fun g => ?_
  exact D.cup_of_zero _ (fun _ _ => rfl) γ g
theorem CupData.d_cupC_eq_zero_of_cocycle {q : ℕ} (z : (Fin q → ΓM) → Fn aM Λ)
    (hz : (inhomogeneousCochains.d (coef aM Λ ιM) q).hom z = 0) :
    (inhomogeneousCochains.d (coef aP Λ ιP) (b + q)).hom (D.cupCochain aP aM z) = 0 := by
  funext γ
  refine Fn.ext (a := aP) (N := Λ) fun g => ?_
  refine (D.d_cupCochain aP aM z γ g).trans ?_
  rw [D.cup_of_zero _ (fun γ' m => by rw [hz]; rfl), mul_zero]
  rfl
theorem isCob_zero {k G : Type} [CommRing k] [Group G] (M : Rep k G) (n : ℕ) : IsCob M n 0 := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, map_zero _⟩
theorem CupData.isCoboundary_cupCochain {q : ℕ} (z : (Fin q → ΓM) → Fn aM Λ) (hz : IsCob (coef aM Λ ιM) q z) :
    IsCob (coef aP Λ ιP) (b + q) (D.cupCochain aP aM z) := by
  cases q with
  | zero =>
    have : z = 0 := hz
    rw [this, D.cupCochain_zero aP aM]
    exact isCob_zero _ _
  | succ q =>
    obtain ⟨w, rfl⟩ := hz
    refine ⟨(-1 : T) ^ b • D.cupCochain aP aM w, ?_⟩
    rw [map_smul]
    funext γ
    refine Fn.ext fun g => ?_
    have e := D.d_cupCochain aP aM w γ g
    refine (negpow_val aP b _ g).trans ((congrArg (fun t => (-1 : Λ) ^ b * t) e).trans ?_)
    rw [← mul_assoc, ← mul_pow]
    simp only [mul_neg, mul_one, neg_neg, one_pow, one_mul]
    rfl
end data
end CupProductInjectivity₂
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CupProductInjectivity₂
section alpha
variable {S Λ V ΓP ΓM Pa Ma T : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [AddCommGroup V] [Module Λ V]
  [Group ΓP] [Group ΓM] [Group Pa] [Group Ma] [CommRing T] [Algebra S T]
  {ιP : ΓP →* Pa} {ιM : ΓM →* Ma} {LP : Level S Pa} {LM : Level S Ma} {b : ℕ}
  (D : CupData (Λ := Λ) ιP ιM LP LM V b) (aP : LP.Act T) (aM : LM.Act T)
  (h1 : ∀ t, aM.op t - MonoidAlgebra.mapDomain D.pr (aP.op t) ∈ LM.ideal)
  (h2 : ∀ t, ∀ h ∈ (aP.op t).coeff.support, ∀ g, D.y (g * h) = D.y g) (q : ℕ)
def CupData.psi : cocycles (coef aM Λ ιM) q ⟶ cocycles (coef aP Λ ιP) (b + q) :=
  (groupCohomology.inhomogeneousCochains (coef aP Λ ιP)).liftCycles
    (iCocycles (coef aM Λ ιM) q ≫ ModuleCat.ofHom (D.cupCochainLinear aP aM h1 h2 q)) (b + q + 1) (by simp) (by
      rw [inhomogeneousCochains.d_def]
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      exact D.d_cupC_eq_zero_of_cocycle aP aM _ (d_cocycle _ q z))
theorem CupData.psi_i (z : cocycles (coef aM Λ ιM) q) :
    iCocycles (coef aP Λ ιP) (b + q) (D.psi aP aM h1 h2 q z) = D.cupCochain aP aM (iCocycles (coef aM Λ ιM) q z) :=
  congr(($(HomologicalComplex.liftCycles_i (groupCohomology.inhomogeneousCochains (coef aP Λ ιP))
    (iCocycles (coef aM Λ ιM) q ≫ ModuleCat.ofHom (D.cupCochainLinear aP aM h1 h2 q)) (b + q + 1) (by simp) (by
      rw [inhomogeneousCochains.d_def]
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      exact D.d_cupC_eq_zero_of_cocycle aP aM _ (d_cocycle _ q z)))).hom z)
theorem CupData.exists_alpha : ∃ α : coh aM Λ ιM q →ₗ[T] coh aP Λ ιP (b + q),
    ∀ z, α (π (coef aM Λ ιM) q z) = π (coef aP Λ ιP) (b + q) (D.psi aP aM h1 h2 q z) := by
  let πM : cocycles (coef aM Λ ιM) q →ₗ[T] coh aM Λ ιM q := (π (coef aM Λ ιM) q).hom
  let F : cocycles (coef aM Λ ιM) q →ₗ[T] coh aP Λ ιP (b + q) :=
    (π (coef aP Λ ιP) (b + q)).hom ∘ₗ (D.psi aP aM h1 h2 q).hom
  have hker : LinearMap.ker πM ≤ LinearMap.ker F := fun z hz => by
    have hc := (pi_zero_iff (coef aM Λ ιM) q z).1 hz
    have h3 := D.isCoboundary_cupCochain aP aM _ hc
    rw [← D.psi_i aP aM h1 h2 q z] at h3
    exact (pi_zero_iff (coef aP Λ ιP) (b + q) _).2 h3
  let e := πM.quotKerEquivOfSurjective (pi_surj (coef aM Λ ιM) q)
  refine ⟨(LinearMap.ker πM).liftQ F hker ∘ₗ e.symm.toLinearMap, fun z => ?_⟩
  have h4 : e.symm (πM z) = Submodule.Quotient.mk z := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  show (LinearMap.ker πM).liftQ F hker (e.symm (πM z)) = _
  rw [h4]
  rfl
end alpha
theorem cupMap_aux : CupMap := by
  intro S Λ V ΓP ΓM Pa Ma T _ _ _ _ _ _ _ _ _ ιP ιM LP LM b B X _ _ aP aM q h1 h2
  obtain ⟨α, hα⟩ := (dataOf X).exists_alpha aP aM h1 h2 q
  refine ⟨α, fun z => ⟨(dataOf X).psi aP aM h1 h2 q z, fun γ g => ?_, hα z⟩⟩
  rw [(dataOf X).psi_i aP aM h1 h2 q z]
  rfl
section transport
theorem neg_one_pow_smul_eq_neg_one_pow_smul {k k' A : Type} [CommRing k] [CommRing k'] [AddCommGroup A] [Module k A] [Module k' A]
    (n : ℕ) (v : A) : (-1 : k) ^ n • v = (-1 : k') ^ n • v := by
  rcases Nat.even_or_odd n with h | h <;> simp [h.neg_one_pow]
variable {k k' G A : Type} [CommRing k] [CommRing k'] [Group G] [AddCommGroup A] [Module k A] [Module k' A]
  (r : Representation k G A) (r' : Representation k' G A)
theorem d_of_rho (h : ∀ g v, r g v = r' g v) (n : ℕ) (f : (Fin n → G) → A) :
    (inhomogeneousCochains.d (Rep.of r) n).hom f = (inhomogeneousCochains.d (Rep.of r') n).hom f := by
  funext γ
  rw [inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply]
  exact congrArg₂ (· + ·) (h _ _) (Finset.sum_congr rfl fun j _ => neg_one_pow_smul_eq_neg_one_pow_smul _ _)
theorem of_rho (h : ∀ g v, r g v = r' g v) {n : ℕ} {f : (Fin n → G) → A} (hf : IsCoc (Rep.of r) n f) :
    IsCoc (Rep.of r') n f := (d_of_rho r r' h n f).symm.trans hf
theorem cob_of_rho (h : ∀ g v, r g v = r' g v) {n : ℕ} {f : (Fin n → G) → A} (hf : IsCob (Rep.of r) n f) :
    IsCob (Rep.of r') n f := by
  cases n with
  | zero => exact hf
  | succ n =>
    obtain ⟨w, hw⟩ := hf
    exact ⟨w, (d_of_rho r r' h n w).symm.trans hw⟩
end transport
section chars
variable {S Λ Γ 𝒢 : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [Group Γ] [Group 𝒢]
theorem mem_stabAt (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (g : 𝒢) (γ : Γ) :
    γ ∈ stabAt ι K g ↔ g⁻¹ * ι γ * g ∈ K := by
  simp [stabAt, Subgroup.mem_comap]
theorem toLev_val (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (g : 𝒢) (x : stabAt ι K g) :
    ((toLev ι K g x : K) : 𝒢) = g⁻¹ * ι x * g := by
  have e : ((toLev ι K g x : K) : 𝒢) = MulAut.conj g⁻¹ (ι x) := rfl
  rw [e, MulAut.conj_apply, inv_inv]
variable (L : Level S 𝒢) (ι : Γ →* 𝒢) (g : 𝒢)
def stabiliserCharacter (Λ : Type) [CommRing Λ] [Algebra S Λ] : stabAt ι L.K g →* Λˣ :=
  (Units.map (algebraMap S Λ : S →* Λ)).comp (L.χ.comp (toLev ι L.K g))⁻¹
theorem compRep_rho (χ : stabAt ι L.K g →* Λˣ)
    (h : ∀ x, χ x = Units.map (algebraMap S Λ : S →* Λ) (L.χ (toLev ι L.K g x))⁻¹) (x : stabAt ι L.K g) (v : Λ) :
    (compRep L ι g Λ).ρ x v = (chRep χ).ρ x v := by
  show (((L.χ (toLev ι L.K g x))⁻¹ : Sˣ) : S) • v = (χ x : Λ) • v
  rw [Algebra.smul_def, h, smul_eq_mul]
  rfl
end chars
end CupProductInjectivity₂
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CupProductInjectivity₂
def blocksPullback {Λ V R R' : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] [Group R] [Group R'] {b : ℕ}
    (B : Blocks Λ V R b) (f : R' →* R) : Blocks Λ V R' b where
  ρ := B.ρ.comp f
  σ := B.σ
  s := B.s
  orth := B.orth
  comm i r := B.comm i (f r)
  four := B.four
  six := B.six
  bl := B.bl
  mono := B.mono
  φ := B.φ
  proj := B.proj
  alt := B.alt
  ξ := B.ξ.comp f
  eqv r v := B.eqv (f r) v
  v₀ := B.v₀
  mem := B.mem
  one := B.one
  eig ψ r := B.eig ψ (f r)
theorem headProd_map {G H : Type} [Group G] [Group H] (f : G →* H) {n : ℕ} (γ : Fin n → G) (j : ℕ) :
    headProd (fun i => f (γ i)) j = f (headProd γ j) := by
  unfold headProd
  rw [map_list_prod, List.map_take, List.map_ofFn]
  rfl
section comp
variable {S Λ V ΓP ΓM Pa Ma : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [AddCommGroup V] [Module Λ V]
  [Group ΓP] [Group ΓM] [Group Pa] [Group Ma] {ιP : ΓP →* Pa} {ιM : ΓM →* Ma} {LP : Level S Pa} {LM : Level S Ma}
  {b : ℕ} {B : Blocks Λ V LM.K b} (X : Strat ιP ιM LP LM B) (m : Ma)
theorem projection_conj_section (γ : ΓP) : X.pr ((X.sec m)⁻¹ * ιP γ * X.sec m) = m⁻¹ * ιM (X.prq γ) * m := by
  simp [map_mul, X.projectionSection, X.stratumProjectionRational]
def piQ : stabAt ιP LP.K (X.sec m) →* stabAt ιM LM.K m :=
  (X.prq.comp (stabAt ιP LP.K (X.sec m)).subtype).codRestrict _ fun γ =>
    (mem_stabAt ιM LM.K m _).2 (by
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply, ← projection_conj_section]
      exact X.prK _ ((mem_stabAt ιP LP.K _ _).1 γ.2))
theorem stabilizerProjection_val (γ : stabAt ιP LP.K (X.sec m)) : (piQ X m γ : ΓM) = X.prq γ := rfl
theorem stabilizerProjection_surjective : Function.Surjective (piQ X m) := fun q' =>
  ⟨⟨X.leviSection q', (mem_stabAt ιP LP.K _ _).2 (by
    have := X.secK _ ((mem_stabAt ιM LM.K m _).1 q'.2)
    rw [map_mul, map_mul, map_inv, X.sec_rat] at this
    exact this)⟩, Subtype.ext (X.proj_leviSection _)⟩
theorem toLevel_stabilizerProjection (γ : stabAt ιP LP.K (X.sec m)) :
    toLev ιM LM.K m (piQ X m γ) =
      ⟨X.pr (toLev ιP LP.K (X.sec m) γ), X.prK _ (toLev ιP LP.K (X.sec m) γ).2⟩ := by
  refine Subtype.ext ?_
  rw [toLev_val]
  show _ = X.pr (toLev ιP LP.K (X.sec m) γ : Pa)
  rw [toLev_val, projection_conj_section, stabilizerProjection_val]
def xc (γ : stabAt ιP LP.K (X.sec m)) : V := X.y ((ιP γ.1)⁻¹ * X.sec m) - X.y (X.sec m)
theorem stabilizerCocycle_mul (γ₁ γ₂ : stabAt ιP LP.K (X.sec m)) :
    xc X m (γ₁ * γ₂) = xc X m γ₁ + (blocksPullback B (toLev ιM LM.K m)).ρ (piQ X m γ₁) (xc X m γ₂) := by
  have h := X.yK ((ιP (γ₁ * γ₂).1)⁻¹ * X.sec m) ((ιP γ₁.1)⁻¹ * X.sec m) (toLev ιP LP.K (X.sec m) γ₁)
  have e1 : (ιP (γ₁ * γ₂).1)⁻¹ * X.sec m * (toLev ιP LP.K (X.sec m) γ₁ : Pa) = (ιP γ₂.1)⁻¹ * X.sec m := by
    rw [toLev_val]
    simp [mul_assoc]
  have e2 : (ιP γ₁.1)⁻¹ * X.sec m * (toLev ιP LP.K (X.sec m) γ₁ : Pa) = X.sec m := by
    rw [toLev_val]
    simp [mul_assoc]
  rw [e1, e2] at h
  have e3 : (blocksPullback B (toLev ιM LM.K m)).ρ (piQ X m γ₁) (xc X m γ₂) =
      B.ρ ⟨X.pr (toLev ιP LP.K (X.sec m) γ₁), X.prK _ (toLev ιP LP.K (X.sec m) γ₁).2⟩ (xc X m γ₂) := by
    rw [← toLevel_stabilizerProjection]
    rfl
  rw [e3]
  have e4 : B.ρ ⟨X.pr (toLev ιP LP.K (X.sec m) γ₁), X.prK _ (toLev ιP LP.K (X.sec m) γ₁).2⟩ (xc X m γ₂) =
      X.y ((ιP (γ₁ * γ₂).1)⁻¹ * X.sec m) - X.y ((ιP γ₁.1)⁻¹ * X.sec m) := h
  rw [e4]
  simp only [xc]
  abel
theorem stabilizerCocycle_eq_sub {n : ℕ} (γ : Fin n → stabAt ιP LP.K (X.sec m)) (j : ℕ) (hj : j < n) :
    (blocksPullback B (toLev ιM LM.K m)).ρ (piQ X m (headProd γ j)) (xc X m (γ ⟨j, hj⟩)) =
      X.y ((ιP (headProd (fun i => (γ i).1) (j + 1)))⁻¹ * X.sec m) -
        X.y ((ιP (headProd (fun i => (γ i).1) j))⁻¹ * X.sec m) := by
  have h := stabilizerCocycle_mul X m (headProd γ j) (γ ⟨j, hj⟩)
  rw [← headProd_succ γ hj] at h
  have e : ∀ j, headProd (fun i => (γ i).1) j = (headProd γ j).1 := fun j =>
    headProd_map (stabAt ιP LP.K (X.sec m)).subtype γ j
  rw [e, e]
  have h2 : (blocksPullback B (toLev ιM LM.K m)).ρ (piQ X m (headProd γ j)) (xc X m (γ ⟨j, hj⟩)) =
      xc X m (headProd γ (j + 1)) - xc X m (headProd γ j) := by
    rw [h]
    abel
  rw [h2]
  simp only [xc]
  abel
theorem fn_step (f : Ma → Λ) (hf : f ∈ LM.sub Λ) (c : stabAt ιP LP.K (X.sec m)) :
    f (X.pr ((ιP c.1)⁻¹ * X.sec m)) = (stabiliserCharacter LM ιM m Λ (piQ X m c) : Λ) * f m := by
  let r := toLev ιM LM.K m (piQ X m c)
  have h := hf r⁻¹ m
  have e : X.pr ((ιP c.1)⁻¹ * X.sec m) = m * ((r⁻¹ : LM.K) : Ma) := by
    have e1 : (r : Ma) = m⁻¹ * ιM (X.prq c.1) * m := toLev_val ιM LM.K m (piQ X m c)
    rw [InvMemClass.coe_inv, e1, map_mul, map_inv, X.projectionSection, X.stratumProjectionRational]
    simp [mul_assoc]
  rw [e, h, Algebra.smul_def, map_inv]
  rfl
theorem char_eq (γ : stabAt ιP LP.K (X.sec m)) :
    ((stabiliserCharacter LM ιM m Λ * (blocksPullback B (toLev ιM LM.K m)).ξ).comp (piQ X m)) γ =
      Units.map (algebraMap S Λ : S →* Λ) (LP.χ (toLev ιP LP.K (X.sec m) γ))⁻¹ := by
  let k := toLev ιP LP.K (X.sec m) γ
  have hu : Units.map (algebraMap S Λ : S →* Λ) (LP.χ k) * B.ξ ⟨X.pr k, X.prK k k.2⟩ =
      Units.map (algebraMap S Λ : S →* Λ) (LM.χ ⟨X.pr k, X.prK k k.2⟩) := Units.ext (X.chr k)
  have e1 : ((stabiliserCharacter LM ιM m Λ * (blocksPullback B (toLev ιM LM.K m)).ξ).comp (piQ X m)) γ =
      (Units.map (algebraMap S Λ : S →* Λ) (LM.χ ⟨X.pr k, X.prK k k.2⟩))⁻¹ * B.ξ ⟨X.pr k, X.prK k k.2⟩ := by
    have e2 := toLevel_stabilizerProjection X m γ
    show Units.map (algebraMap S Λ : S →* Λ) (LM.χ (toLev ιM LM.K m (piQ X m γ)))⁻¹ *
      B.ξ (toLev ιM LM.K m (piQ X m γ)) = _
    rw [e2, map_inv]
  rw [e1, ← hu, mul_inv, mul_assoc, inv_mul_cancel, mul_one, map_inv]
end comp
end CupProductInjectivity₂
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CupProductInjectivity₂
section step
variable {S Λ V ΓP ΓM Pa Ma T : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [AddCommGroup V] [Module Λ V]
  [Group ΓP] [Group ΓM] [Group Pa] [Group Ma] {ιP : ΓP →* Pa} {ιM : ΓM →* Ma} {LP : Level S Pa} {LM : Level S Ma}
  {b : ℕ} {B : Blocks Λ V LM.K b} [CommRing T] [Algebra S T] {aP : LP.Act T} {aM : LM.Act T}
abbrev compRho {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (L : Level S 𝒢) (ι : Γ →* 𝒢) (g : 𝒢) :
    Representation S (stabAt ι L.K g) Λ := (compRep L ι g Λ).ρ
abbrev chRho {Q : Type} [Group Q] (χ : Q →* Λˣ) : Representation Λ Q Λ := (chRep χ).ρ
theorem comp_step (h1 : GrpInj) (X : Strat ιP ιM LP LM B) (m : Ma) {q : ℕ} (zf : (Fin q → ΓM) → Fn aM Λ)
    (cz : (Fin (b + q) → ΓP) → Fn aP Λ)
    (hv : ∀ γ g, Fn.val (cz γ) g = X.cup (fun γ' => Fn.val (zf γ')) γ g)
    (hP : IsCob (compRep LP ιP (X.sec m) Λ) (b + q) fun γ => (cz fun i => (γ i).1).val (X.sec m))
    (hM : IsCoc (compRep LM ιM m Λ) q fun γ => (zf fun i => (γ i).1).val m) :
    IsCob (compRep LM ιM m Λ) q fun γ => (zf fun i => (γ i).1).val m := by
  let χ := stabiliserCharacter LM ιM m Λ
  let B' := blocksPullback B (toLev ιM LM.K m)
  let zQ : (Fin q → stabAt ιM LM.K m) → Λ := fun γ => (zf fun i => (γ i).1).val m
  have hχ : ∀ x, χ x = Units.map (algebraMap S Λ : S →* Λ) (LM.χ (toLev ιM LM.K m x))⁻¹ := fun x => rfl
  have hcoc : IsCoc (chRep χ) q zQ :=
    of_rho (compRho LM ιM m) (chRho χ) (compRep_rho LM ιM m χ hχ) hM
  have hlat : IsLatticeSubgroup Λ (piQ X m).ker (xc X m) := by
    have e : (piQ X m).ker = (X.prq.comp (stabAt ιP LP.K (X.sec m)).subtype).ker :=
      MonoidHom.ker_codRestrict _ _ _
    rw [e]
    exact X.lat m
  have hfun : (fun γ : Fin (b + q) → stabAt ιP LP.K (X.sec m) => (cz fun i => (γ i).1).val (X.sec m)) =
      fun γ => (B'.φ (fun j => B'.ρ (piQ X m (headProd γ j)) (xc X m (γ (Fin.castAdd q j)))) *
        (χ (piQ X m (headProd γ b)) * zQ fun i => piQ X m (γ (Fin.natAdd b i))) : Λ) := by
    funext γ
    rw [hv]
    have e : ∀ j, headProd (fun i => (γ i).1) j = (headProd γ j).1 := fun j =>
      headProd_map (stabAt ιP LP.K (X.sec m)).subtype γ j
    unfold Strat.cup
    congr 1
    · refine congrArg B.φ (funext fun j => ?_)
      exact (stabilizerCocycle_eq_sub X m γ j (by omega)).symm
    · let v : Fin q → ΓM := fun i => X.prq (γ (Fin.natAdd b i)).1
      have h4 := fn_step X m (Fn.val (zf v)) (zf v).2 (headProd γ b)
      show Fn.val (zf v) (X.pr ((ιP (headProd (fun i => (γ i).1) b))⁻¹ * X.sec m)) = _
      rw [e]
      exact h4
  have hcob : IsCob (chRep ((χ * B'.ξ).comp (piQ X m))) (b + q)
      (fun γ => (B'.φ (fun j => B'.ρ (piQ X m (headProd γ j)) (xc X m (γ (Fin.castAdd q j)))) *
        (χ (piQ X m (headProd γ b)) * zQ fun i => piQ X m (γ (Fin.natAdd b i))) : Λ)) := by
    rw [← hfun]
    exact cob_of_rho (compRho LP ιP (X.sec m)) (chRho ((χ * B'.ξ).comp (piQ X m)))
      (compRep_rho LP ιP (X.sec m) _ (char_eq X m)) hP
  have h3 := h1 Λ V _ _ b q B' (piQ X m) (xc X m) χ zQ (stabilizerProjection_surjective X m) (stabilizerCocycle_mul X m) hlat hcoc hcob
  exact cob_of_rho (chRho χ) (compRho LM ιM m) (fun x v => (compRep_rho LM ιM m χ hχ x v).symm) h3
end step
theorem cupInj_aux (h1 : GrpInj) (h2 : CompTest) : CupInj := by
  intro S Λ V ΓP ΓM Pa Ma T _ _ _ _ _ _ _ _ _ ιP ιM LP LM b B X _ _ aP aM q α hα
  refine (injective_iff_map_eq_zero α).2 fun c hc => ?_
  obtain ⟨z, rfl⟩ := pi_surj (coef aM Λ ιM) q c
  obtain ⟨z', hv, hz⟩ := hα z
  rw [hz] at hc
  have hcob := (pi_zero_iff _ _ z').1 hc
  refine (pi_zero_iff _ _ z).2 ?_
  have hcoc : IsCoc (coef aM Λ ιM) q (iCocycles _ q z) := d_cocycle _ q z
  have hcocP : IsCoc (coef aP Λ ιP) (b + q) (iCocycles _ _ z') := d_cocycle _ _ z'
  have hR : ∀ {𝒢 Γ : Type} [Group 𝒢] [Group Γ] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (g : 𝒢),
      ∃ γ, ∃ y ∈ (Set.univ : Set 𝒢), y⁻¹ * (ι γ * g) ∈ K := fun ι K g =>
    ⟨1, g, trivial, by simp [one_mem]⟩
  have cM := h2 S T ΓM Ma LM aM ιM Λ q _ Set.univ (hR ιM LM.K) hcoc
  have cP := h2 S T ΓP Pa LP aP ιP Λ (b + q) _ Set.univ (hR ιP LP.K) hcocP
  exact cM.1 fun m _ => comp_step h1 X m _ _ hv ((cP.2 (X.sec m)).2 hcob) (cM.2 m).1
end CupProductInjectivity₂
theorem cupMap : CupMap := CupProductInjectivity₂.cupMap_aux
theorem cupInj (h1 : GrpInj) (h2 : CompTest) : CupInj := CupProductInjectivity₂.cupInj_aux h1 h2
end ArithmeticGroupCohomology
end
end
