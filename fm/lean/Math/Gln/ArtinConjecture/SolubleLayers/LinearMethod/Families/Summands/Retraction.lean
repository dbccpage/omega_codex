import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.Basic
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Op.OperatorSummands
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ MatrixComplex₂ LevelCochainComplex₄)
open ZetaEigenvalues (coboundaryLinearMap co bd capBilinearMap₂)
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {R A δ : Type} [CommRing R] [CommRing A] [Fintype δ] [DecidableEq δ]
  (L : Level K N R δ) (y : R →+* A)

abbrev lev : Level K N A δ := ⟨L.U, L.neat, y.mapMatrix.toMonoidHom.comp L.σ⟩

def bc : AdelicCochain K N R δ →ₛₗ[y] AdelicCochain K N A δ := ⟨⟨fun η s a i => y (η s a i), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

@[simp] theorem baseChangeCochain_apply (η : AdelicCochain K N R δ) (s a i) : bc y η s a i = y (η s a i) := rfl

theorem coboundary_cochain_formula (η : AdelicCochain K N R δ) : cob (bc y η) = bc y (cob η) := by ext s a i; simp only [baseChangeCochain_apply, Z.K.cob_apply, Z.K.map_cob]

theorem isCochain_baseChange {η} (h : L.IsCo η) : (lev L y).IsCo (bc y η) :=
  ⟨by ext; simp [h.nil], fun _ _ _ => by ext; simp [h.left], fun u _ _ => by ext; simp [h.right u, vecMul, dotProduct]⟩

theorem isCo_cob {η} (h : L.IsCo η) : L.IsCo (cob η) :=
  ⟨rfl, fun γ s a => by simp only [Z.K.cob_map, Z.K.cob_apply, h.left], fun u s a => by
    simp only [Z.K.cob_apply, h.right]; exact (Z.K.map_cob (L.σ u).vecMulLinear _ _).symm⟩

theorem exists_delta : ∃ (o : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N → List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) (ξ : _ → δ → AdelicCochain K N R δ), (∀ x i, L.IsCo (ξ x i)) ∧
    (∀ x s a, x ≠ o (s, a) → ∀ i, ξ x i s a = 0) ∧ ∀ (A : Type) [CommRing A] (y : R →+* A) η, (lev L y).IsCo η →
      ∀ s a, ∑ i, η (o (s, a)).1 (o (s, a)).2 i • bc y (ξ (o (s, a)) i) s a = η s a := by
  classical
  let b (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) := iK K N (s.headD 1)⁻¹ * a
  let u (a : FiniteAdelicGeneralLinear₂ K N) : L.U := ⟨(a : _ ⧸ L.U).out⁻¹ * a, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩
  have hu (a) (v : L.U) : u (a * v) = u a * v := Subtype.ext (by simp [u, mul_assoc])
  let o (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) := (x.1.map ((x.1.headD 1)⁻¹ * ·), (b x.1 x.2 : _ ⧸ L.U).out)
  refine ⟨o, fun x i s a => if s ≠ [] ∧ x = o (s, a) then L.σ (u (b s a)) i else 0, fun x i => ⟨by ext; simp, fun γ s a => ?_, fun v s a => ?_⟩,
    fun x s a n i => by simp [n], fun A _ y η h s a => ?_⟩
  · cases s <;> simp [o, b, mul_assoc, Function.comp_def]
  · simp only [o, b, ← mul_assoc, hu, QuotientGroup.mk_mul_of_mem _ v.2, map_mul]
    split_ifs; exacts [rfl, (zero_vecMul _).symm]
  · by_cases e : s = []
    · ext; simp [e, h.nil]
    have := h.right (u (b s a)) (o (s, a)).1 (o (s, a)).2
    rw [show (o (s, a)).2 * (u (b s a)).1 = b s a from mul_inv_cancel_left _ _] at this
    rw [(h.left (s.headD 1)⁻¹ s a).symm.trans this]
    ext; simp [e, vecMul, dotProduct]

theorem continuous_cob {I M : Type} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] : Continuous (cob (I := I) (A := M)) :=
  continuous_pi fun s => by
    induction s with
    | nil => exact continuous_const
    | cons x s ih => exact (continuous_apply s).sub (ih.comp (continuous_pi fun t => continuous_apply (x :: t)))

theorem ext_of_baseChange [TopologicalSpace A] [DiscreteTopology A] {I : Type} (F G : AdelicCochain K N A δ →ₗ[A] I → A) (f : Continuous F) (g : Continuous G)
    (e : ∀ η, L.IsCo η → F (bc y η) = G (bc y η)) {η} (h : (lev L y).IsCo η) : F η = G η := by
  obtain ⟨o, ξ, mem, z, sum⟩ := exists_delta L
  have : HasSum (fun x : _ × _ => ∑ i, η x.1 x.2 i • bc y (ξ x i)) η := Pi.hasSum.2 fun s => Pi.hasSum.2 fun a => by
    rw [← sum A y η h s a]
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact hasSum_single (o (s, a)) fun x n => by ext; simp [z x s a n]
  exact (this.map F f).unique ((this.map G g).congr_fun fun x => by simp [e _ (mem _ _)])

def dd : co L →ₗ[R] co L := coboundaryLinearMap.restrict fun _ => isCo_cob L

theorem exists_finite [IsTotallyComplex K] : ∃ (h : co L →ₗ[R] co L) (T : Finset ((List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) × δ)) (ξ : _ → co L),
    ∀ η : co L, ∑ x ∈ T, η.1 x.1.1 x.1.2 x.2 • ξ x = η - h (dd L η) - dd L (h η) := by
  classical
  obtain ⟨T, P, H, H0, -, eqv, supp, e⟩ := L.neat.exists_dominate
  obtain ⟨o, ξ, mem, z, sum⟩ := exists_delta L
  obtain ⟨h, hh⟩ : ∃ h : co L →ₗ[R] co L, ∀ η, (h η).1 = fun s a => integ (H s a) η.1 := by
    refine ⟨LinearMap.restrict (⟨⟨fun η s a => integ (H s a) η, fun _ _ => ?_⟩, fun r _ => ?_⟩ : AdelicCochain K N R δ →ₗ[R] AdelicCochain K N R δ)
      fun η (m : L.IsCo η) => show L.IsCo fun s a => integ (H s a) η from ?_, fun _ => rfl⟩
    · funext s a; simp only [integ, Pi.add_apply, smul_add, Finsupp.sum_add]
    · funext s a; simp only [integ, Pi.smul_apply, Finsupp.smul_sum, RingHom.id_apply, smul_comm r]
    have (γ s a) (u : L.U) : integ (H (List.map (γ * ·) s) (iK K N γ * a * u)) η = integ (H s a) η ᵥ* L.σ u := by
      rw [eqv γ s a u u.2, integ, Finsupp.sum_mapDomain_index (by simp) (by simp only [add_smul, implies_true])]
      simp only [integ, Finsupp.sum, m.right, m.left, sum_vecMul, smul_vecMul]
    exact ⟨by ext; simp [H0, integ], fun γ s a => by simpa using this γ s a 1, fun u s a => by simpa using this 1 s a u⟩
  let Q : co L →ₗ[R] co L := .id - h ∘ₗ dd L - dd L ∘ₗ h
  have zero (η : co L) (z : ∀ x ∈ T, η.1 x.1 x.2 = 0) : Q η = 0 := Subtype.ext <| funext₂ fun s a => by
    have m : L.IsCo η.1 := η.2
    show η.1 s a - (h (dd L η)).1 s a - cob (h η).1 s a = 0
    rw [hh, hh, sub_sub, sub_eq_zero, e _ η.1 m.nil s a, show integ (P s a) η.1 = 0 from Finset.sum_eq_zero fun x hx => ?_, zero_add]; rfl
    obtain ⟨t, ht, γ, u, hu, rfl⟩ := supp s a x hx
    simp [m.right ⟨u, hu⟩, m.left, z t ht]
  refine ⟨h, T.image o ×ˢ .univ, fun x => Q ⟨ξ x.1 x.2, mem _ _⟩, fun η => show _ = Q η from ?_⟩
  simp only [← Q.map_smul, ← map_sum]
  rw [← sub_eq_zero, ← map_sub]
  refine zero _ fun x hx => sub_eq_zero.2 (.trans ?_ (sum R (.id R) η.1 ⟨η.2.1, η.2.2, η.2.3⟩ x.1 x.2))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, Finset.sum_product]
  exact Finset.sum_eq_single_of_mem (o x) (Finset.mem_image_of_mem o hx) fun t _ n => by simp [z t x.1 x.2 n]

variable {L} {rk : ℕ → ℕ} {C : MatrixComplex₂ R rk} {ρ : Representation R L.U (δ → R)}
open CategoryTheory

theorem cc_d (n x) : (C.cc.d n (n + 1)).hom x = C.d n *ᵥ x := by simp [MatrixComplex₂.cc]; rfl

theorem htpy {D : CochainComplex (ModuleCat R) ℕ} {f g : C.cc ⟶ D} (h : Homotopy f g) (n x) :
    (f.f n).hom x = (h.hom (n + 1) n).hom (C.d n *ᵥ x) + (D.d (n - 1) n).hom ((h.hom n (n - 1)).hom x) + (g.f n).hom x := by
  rw [h.comm, prevD_nat, dNext_eq _ (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl), ← cc_d]; rfl

variable (C) in
def bdR : ∀ n, Submodule R (Fin (rk n) → R)
  | 0 => ⊥
  | n + 1 => LinearMap.range (C.d n).mulVecLin

variable (L C) in
structure IsCochainSummand (S : Set (RamanujanSelberg.Pl K)) (T : RamanujanSelberg.Pl K → ℕ → ArtinGalois.Z.GradedMatrixEnd rk R) (I : ∀ n, (Fin (rk n) → R) →ₗ[R] co L)
    (r : ∀ n, co L →ₗ[R] Fin (rk n) → R) : Prop where
  deg : ∀ n x s, s.length ≠ n + 1 → (I n x).1 s = 0
  dI : ∀ n x, dd L (I n x) = I (n + 1) (C.d n *ᵥ x)
  hecke : ∀ w ∉ S, ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ j ≤ N, ∀ n, C.d n * T w j n = T w j (n + 1) * C.d n ∧ ∃ h : _ →ₗ[R] AdelicCochain K N R δ,
    ∀ x, (I n (T w j n *ᵥ x)).1 - sph w (RamanujanSelberg.blockScalarDiagonal j ϖ) (I n x).1 - h (C.d n *ᵥ x) ∈ bd L
  r0 : ∀ η, r 0 (dd L η) = 0
  rd : ∀ n η, r (n + 1) (dd L η) = C.d n *ᵥ r n η
  rI : ∀ n, ∃ h : _ →ₗ[R] Fin (rk n) → R, ∀ x, r n (I n x) - x - h (C.d n *ᵥ x) ∈ bdR C n

open Slant (toL toListCochain_differential trunc_apply) in
theorem exists_isCochainSummand {S T} (hρ : ∀ u x, ρ u⁻¹ x = x ᵥ* L.σ u) (h : ArtinGalois.Z.Summand L.U ρ S C T) : ∃ I r, IsCochainSummand L C S T I r := by
  obtain ⟨i, r, ⟨ri⟩, hk⟩ := h
  have inj (n) : Function.Injective (toL ρ n) := Slant.toCo_inj
  have (n : ℕ) : ∃ q : co L →ₗ[R] (LevelCochainComplex₄ L.U ρ).X n, ∀ η, toL ρ n (q η) = Slant.trunc (n + 1) η.1 :=
    ⟨_, LinearMap.codRestrictOfInjective_comp_apply (Slant.trunc (n + 1) ∘ₗ (co L).subtype) (toL ρ n) (inj n) fun η => Slant.exists_toListCochain_eq_trunc hρ η.2 n⟩
  choose q hq using this
  have comm {D E : CochainComplex (ModuleCat R) ℕ} (f : D ⟶ E) (n x) :
    (E.d n (n + 1)).hom ((f.f n).hom x) = (f.f (n + 1)).hom ((D.d n (n + 1)).hom x) := congrArg (·.hom x) (f.comm n (n + 1))
  refine ⟨fun n => (toL ρ n ∘ₗ (i.f n).hom).codRestrict _ fun _ => Slant.isCo_toCo hρ _, fun n => (r.f n).hom ∘ₗ q n,
    fun n x s => Slant.toCo_deg _, fun n x => Subtype.ext ?_, fun w hw ϖ u j hj n => ?_, fun η => ?_, fun n η => ?_,
    fun n => ⟨(ri.hom (n + 1) n).hom, fun x => ?_⟩⟩
  · exact (toListCochain_differential _).symm.trans (congrArg (toL ρ _) ((comm i n x).trans (congrArg _ (cc_d n x))))
  · obtain ⟨t, t', a, b, ⟨H⟩⟩ := hk w hw j hj
    have a (c) : toL ρ n ((t.f n).hom c) = sph w (RamanujanSelberg.blockScalarDiagonal j ϖ) (toL ρ n c) := funext₂ fun s g => by
      show toCo _ s g = sph w _ (toCo _) s g
      unfold sph toCo; split_ifs
      · exact (a ϖ u n c _ _).trans (by simp only [mul_assoc])
      · simp
    refine ⟨ext_iff_mulVec.2 fun x => ?_, toL ρ n ∘ₗ (H.hom (n + 1) n).hom, fun x => ?_⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact (congrArg _ (b n x).symm).trans ((cc_d n _).symm.trans ((comm t' n x).trans ((b _ _).trans (congrArg _ (cc_d n x)))))
    have := congrArg (toL ρ n) (htpy H n x)
    rw [map_add, map_add] at this
    refine Set.mem_of_eq_of_mem (s := (bd L : Set _)) (sub_eq_of_eq_add' (sub_eq_of_eq_add
      (((congrArg (fun x => toL ρ n ((i.f n).hom x)) (b n x)).symm.trans this).trans (congrArg _ (a ((i.f n).hom x)))))) ?_
    cases n with
    | zero => rw [HomologicalComplex.shape _ _ _ (by simp), ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]; exact zero_mem _
    | succ n => exact ⟨_, Slant.isCo_toCo hρ _, (toListCochain_differential (n := n) _).symm⟩
  · refine (congrArg (r.f 0).hom (inj 0 ?_)).trans (map_zero _)
    rw [hq, map_zero]; funext s
    refine (trunc_apply _ _).trans (ite_eq_right_iff.2 fun e => ?_)
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 e
    exact (sub_zero _).trans η.2.1
  · refine (congrArg (r.f _).hom (inj _ ?_)).trans ((comm r n (q n η)).symm.trans (cc_d _ _))
    rw [hq, toListCochain_differential, hq]; funext s
    rw [trunc_apply]; split_ifs
    · exact Z.K.cob_congr fun t _ _ => by rw [trunc_apply, if_pos (by omega)]; rfl
    · exact Z.K.cob_zero.symm.trans (Z.K.cob_congr fun t _ _ => by rw [trunc_apply, if_neg (by omega)])
  · have e (c m) : q n ⟨toL ρ n c, m⟩ = c := inj n ((hq _ _).trans (Slant.trunc_eq fun _ => Slant.toCo_deg _))
    refine Set.mem_of_eq_of_mem (s := SetLike.coe (B := Fin (rk n) → R) (bdR C n)) (y := (C.cc.d (n - 1) n).hom ((ri.hom n (n - 1)).hom x))
      (sub_eq_of_eq_add' (sub_eq_of_eq_add ((congrArg (r.f n).hom (e ((i.f n).hom x) _)).trans (htpy ri n x)))) ?_
    cases n with
    | zero => exact congrArg (·.hom ((ri.hom 0 0).hom x)) (C.cc.shape 0 0 (by simp))
    | succ n => exact ⟨_, (cc_d n _).symm⟩

theorem IsCochainSummand.finite [IsTotallyComplex K] {S T I r} (H : IsCochainSummand L C S T I r) : ∃ r, IsCochainSummand L C S T I r ∧
    ∃ (J : Finset ((List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) × δ)) (c : ∀ n, _ → Fin (rk n) → R), ∀ n η, r n η = ∑ x ∈ J, η.1 x.1.1 x.1.2 x.2 • c n x := by
  obtain ⟨h, J, ξ, e⟩ := exists_finite L
  have z (η) : dd L (dd L η) = 0 := Subtype.ext (funext fun s => show cob (cob η.1) s = 0 by simp)
  refine ⟨fun n => r n ∘ₗ (.id - h ∘ₗ dd L - dd L ∘ₗ h), ⟨H.deg, H.dI, H.hecke, fun η => by simp [z, H.r0], fun n η => ?_, fun n => ?_⟩,
    J, fun n x => r n (ξ x), fun n η => (congrArg (r n) (e η).symm).trans (by simp)⟩
  · simp only [LinearMap.comp_apply, ← H.rd]; simp [z]
  · obtain ⟨g, hg⟩ := H.rI n
    have b (η) : r n (dd L η) ∈ bdR C n := by cases n; exacts [H.r0 η, ⟨_, (H.rd _ η).symm⟩]
    refine ⟨g - r n ∘ₗ h ∘ₗ I _, fun x => ?_⟩
    convert sub_mem (hg x) (b (h (I n x))) using 1
    simp [H.dI]; abel

end ArtinSoluble.L.Op.OperatorSummands
