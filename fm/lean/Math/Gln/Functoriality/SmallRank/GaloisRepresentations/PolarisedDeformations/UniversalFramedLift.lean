import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.UniversalLiftingRing
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.df1

namespace PolarisedDeformation.df2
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
  · rw [push_push, ← hf₀ g hg]; rfl
  · refine Ideal.Quotient.algHom_ext _ (hu (f'.comp π) fun g hg => ?_)
    rw [← hf' g hg, push_push, AlgHom.comp_toRingHom]

end PolarisedDeformation.df2
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.df2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}

noncomputable def ResidueSubfield₃ (E : Cf l) : Subfield (kl l) :=
  { (rs E).range with
    inv_mem' := fun x hx => by
      obtain ⟨o, rfl⟩ := hx
      by_cases h : rs E o = 0
      · rw [h, inv_zero]; exact ⟨0, map_zero _⟩
      · have hu : IsUnit o := unit_iff.2 fun h' => h (residue_eq_zero_iff_norm_lt_one₃.2 h')
        exact ⟨↑hu.unit⁻¹, eq_inv_of_mul_eq_one_left (by rw [← map_mul, hu.val_inv_mul, map_one])⟩ }

def CommutatorCoefficientMatrix {R : Type} [CommRing R] (c : Fin a × Fin a → Matrix (Fin a) (Fin a) R) :
    Matrix ((Fin a × Fin a) × Fin a × Fin a) (Fin a × Fin a) R := fun x v =>
  (if x.2.1 = v.1 then c x.1 v.2 x.2.2 else 0) - (if v.2 = x.2.2 then c x.1 x.2.1 v.1 else 0)

theorem Lc_mulVec {R : Type} [CommRing R] (c : Fin a × Fin a → Matrix (Fin a) (Fin a) R)
    (D : Matrix (Fin a) (Fin a) R) (x : (Fin a × Fin a) × Fin a × Fin a) :
    (CommutatorCoefficientMatrix c *ᵥ fun v => D v.1 v.2) x = (D * c x.1 - c x.1 * D) x.2.1 x.2.2 := by
  obtain ⟨p, k, m⟩ := x
  simp only [CommutatorCoefficientMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.sub_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem Lc_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (c : Fin a × Fin a → Matrix (Fin a) (Fin a) R) (x) (v) :
    f (CommutatorCoefficientMatrix c x v) = CommutatorCoefficientMatrix (fun p => f.mapMatrix (c p)) x v := by
  simp only [CommutatorCoefficientMatrix, map_sub, RingHom.mapMatrix_apply, Matrix.map_apply]; split_ifs <;> simp

theorem exW (ha : 0 < a) (c : Fin a × Fin a → Matrix (Fin a) (Fin a) (kl l))
    (hc : ∀ p i j, c p i j ∈ (rs E).range)
    (hinj : ∀ D : Matrix (Fin a) (Fin a) (kl l), (∀ p, D * c p = c p * D) →
      D ⟨0, ha⟩ ⟨0, ha⟩ = 0 → D = 0) :
    ∃ (cO : Fin a × Fin a → Matrix (Fin a) (Fin a) (OE E))
      (w : Fin a × Fin a → Fin a → Fin a → Fin a → Fin a → OE E),
      (∀ p, (rs E).mapMatrix (cO p) = c p) ∧ (∀ p k m, w p ⟨0, ha⟩ ⟨0, ha⟩ k m = 0) ∧
      ∀ i j i' j', (i', j') ≠ (⟨0, ha⟩, ⟨0, ha⟩) →
        rs E (∑ p, ∑ k, ∑ m, w p i j k m * CommutatorCoefficientMatrix cO (p, k, m) (i', j')) =
          if (i, j) = (i', j') then 1 else 0 := by
  classical
  choose cO hcO using hc
  let K₀ := ResidueSubfield₃ E
  let cK : Fin a × Fin a → Matrix (Fin a) (Fin a) K₀ := fun p i j => ⟨c p i j, ⟨cO p i j, hcO p i j⟩⟩
  have hcK : (fun p => K₀.subtype.mapMatrix (cK p)) = c := rfl
  let o : Fin a × Fin a := (⟨0, ha⟩, ⟨0, ha⟩)
  let V0 : Submodule K₀ (Fin a × Fin a → K₀) := LinearMap.ker (LinearMap.proj o)
  let f : V0 →ₗ[K₀] ((Fin a × Fin a) × Fin a × Fin a → K₀) := (CommutatorCoefficientMatrix cK).mulVecLin ∘ₗ V0.subtype
  have hmap : ∀ (v : Fin a × Fin a → K₀) x,
      K₀.subtype ((CommutatorCoefficientMatrix cK *ᵥ v) x) = (CommutatorCoefficientMatrix c *ᵥ fun y => K₀.subtype (v y)) x := by
    intro v x
    rw [RingHom.map_mulVec]
    congr 1
    ext x' y'; rw [Matrix.map_apply, Lc_map, hcK]
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    let D : Matrix (Fin a) (Fin a) (kl l) := fun i j => K₀.subtype (v.1 (i, j))
    have hv0 : v.1 o = 0 := v.2
    have hD : D = 0 := hinj D (fun p => sub_eq_zero.1 (by
      ext k m
      have h1 := hmap v.1 (p, k, m)
      rw [show CommutatorCoefficientMatrix cK *ᵥ v.1 = f v from rfl, hv] at h1
      have h2 := Lc_mulVec c D (p, k, m)
      rw [Matrix.zero_apply, ← h2]
      exact h1.symm.trans (by simp))) (by simp [D, hv0, o])
    refine Subtype.ext (funext fun y => ?_)
    have := congrFun (congrFun hD y.1) y.2
    simpa [D] using this
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 finj)
  let Gm := LinearMap.toMatrix' (V0.subtype ∘ₗ g)
  have hG : ∀ v (hv : v ∈ V0), Gm *ᵥ (CommutatorCoefficientMatrix cK *ᵥ v) = v := fun v hv => by
    rw [LinearMap.toMatrix'_mulVec]
    have := LinearMap.congr_fun hg ⟨v, hv⟩
    simpa [f] using congrArg Subtype.val this
  have hG0 : ∀ x, Gm o x = 0 := fun x => by
    simp only [Gm, LinearMap.toMatrix'_apply]
    exact (g (Pi.single x 1)).2
  choose w0 hw0 using fun v x => (Gm v x).2
  let w : Fin a × Fin a → Fin a → Fin a → Fin a → Fin a → OE E :=
    fun p i j k m => if (i, j) = o then 0 else w0 (i, j) (p, k, m)
  have hws : ∀ p i j k m, rs E (w p i j k m) = K₀.subtype (Gm (i, j) (p, k, m)) := by
    intro p i j k m
    by_cases h : (i, j) = o
    · simp only [w, h, if_true, map_zero, hG0]
    · simp only [w, h, if_false]; exact hw0 _ _
  let cM : Fin a × Fin a → Matrix (Fin a) (Fin a) (OE E) := fun p => Matrix.of (cO p)
  refine ⟨cM, w, fun p => by ext i j; exact hcO p i j, fun p k m => by simp [w, o],
    fun i j i' j' hne => ?_⟩
  have key := congrFun (hG (Pi.single (i', j') 1) (by
    change (Pi.single (i', j') (1 : K₀) : Fin a × Fin a → K₀) o = 0
    exact Pi.single_eq_of_ne (Ne.symm hne) _)) (i, j)
  have hcol : CommutatorCoefficientMatrix cK *ᵥ Pi.single (i', j') 1 = fun x => CommutatorCoefficientMatrix cK x (i', j') := by
    ext x; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol] at key
  simp only [Matrix.mulVec, dotProduct] at key
  have e1 : ∀ F : (Fin a × Fin a) × Fin a × Fin a → kl l, ∑ x, F x = ∑ p, ∑ k, ∑ m, F (p, k, m) :=
    fun F => by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun p _ => Fintype.sum_prod_type _
  have hL : ∀ x, rs E (CommutatorCoefficientMatrix cM x (i', j')) = K₀.subtype (CommutatorCoefficientMatrix cK x (i', j')) := fun x => by
    rw [Lc_map, Lc_map, hcK]; congr 1; funext p; ext i j; exact hcO p i j
  simp only [map_sum, map_mul, hws, hL]
  have := congrArg K₀.subtype key
  simp only [map_sum, map_mul] at this
  rw [e1] at this
  rw [this, Pi.single_apply]
  split_ifs <;> simp

end PolarisedDeformation.df2
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.df1

namespace PolarisedDeformation.df2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}

theorem sum_comm_four₃ {R : Type} [AddCommMonoid R] {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → R) :
    ∑ p, ∑ k, ∑ m, ∑ v, f p k m v = ∑ v, ∑ p, ∑ k, ∑ m, f p k m v := by
  have h1 : ∀ p k, ∑ m, ∑ v, f p k m v = ∑ v, ∑ m, f p k m v := fun p k => Finset.sum_comm
  simp_rw [h1]
  have h2 : ∀ p, ∑ k, ∑ v, ∑ m, f p k m v = ∑ v, ∑ k, ∑ m, f p k m v := fun p => Finset.sum_comm
  simp_rw [h2]
  exact Finset.sum_comm

noncomputable def LinearMatrixCombination {R : Type} [CommRing R] [Algebra (OE E) R]
    (w : Fin a × Fin a → Fin a → Fin a → Fin a → Fin a → OE E)
    (X : Fin a × Fin a → Matrix (Fin a) (Fin a) R) : Matrix (Fin a) (Fin a) R :=
  fun i j => ∑ p, ∑ k, ∑ m, algebraMap (OE E) R (w p i j k m) * X p k m

variable {R : Type} [CommRing R] [Algebra (OE E) R]
  {w : Fin a × Fin a → Fin a → Fin a → Fin a → Fin a → OE E}

theorem Wl_map_sub (X Y : Fin a × Fin a → Matrix (Fin a) (Fin a) R) :
    LinearMatrixCombination w (fun p => X p - Y p) = LinearMatrixCombination w X - LinearMatrixCombination w Y := by
  ext; simp [LinearMatrixCombination, mul_sub, Finset.sum_sub_distrib]

theorem Wl_map_add (X Y : Fin a × Fin a → Matrix (Fin a) (Fin a) R) :
    LinearMatrixCombination w (fun p => X p + Y p) = LinearMatrixCombination w X + LinearMatrixCombination w Y := by
  ext; simp [LinearMatrixCombination, mul_add, Finset.sum_add_distrib]

theorem MI_Wl_of_forall (I : Ideal R) {X : Fin a × Fin a → Matrix (Fin a) (Fin a) R} (h : ∀ p, EntriesMemIdeal₂ I (X p)) :
    EntriesMemIdeal₂ I (LinearMatrixCombination w X) := fun _ _ =>
  Ideal.sum_mem _ fun p _ => Ideal.sum_mem _ fun k _ => Ideal.sum_mem _ fun m _ =>
    I.mul_mem_left _ (h p k m)

theorem Wl_commutator_eq_sum (cO : Fin a × Fin a → Matrix (Fin a) (Fin a) (OE E)) (D : Matrix (Fin a) (Fin a) R)
    (i j : Fin a) :
    LinearMatrixCombination w (fun p => D * (algebraMap (OE E) R).mapMatrix (cO p) -
      (algebraMap (OE E) R).mapMatrix (cO p) * D) i j =
      ∑ v : Fin a × Fin a, algebraMap (OE E) R (∑ p, ∑ k, ∑ m, w p i j k m * CommutatorCoefficientMatrix cO (p, k, m) v) *
        D v.1 v.2 := by
  have h1 : ∀ p k m, (D * (algebraMap (OE E) R).mapMatrix (cO p) -
      (algebraMap (OE E) R).mapMatrix (cO p) * D) k m =
      ∑ v, algebraMap (OE E) R (CommutatorCoefficientMatrix cO (p, k, m) v) * D v.1 v.2 := fun p k m => by
    rw [← Lc_mulVec (fun p => (algebraMap (OE E) R).mapMatrix (cO p)) D (p, k, m)]
    simp only [Matrix.mulVec, dotProduct, Lc_map]
  simp only [LinearMatrixCombination, h1, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
  rw [sum_comm_four₃]
  simp only [mul_assoc]

theorem linearMatrixCombination_commutator_sub_mem (A : CompleteNoetherianLocalAlgebra E) (ha : 0 < a) {w : Fin a × Fin a → Fin a → Fin a → Fin a → Fin a → OE E}
    {cO : Fin a × Fin a → Matrix (Fin a) (Fin a) (OE E)}
    (hw : ∀ i j i' j', (i', j') ≠ (⟨0, ha⟩, ⟨0, ha⟩) →
      rs E (∑ p, ∑ k, ∑ m, w p i j k m * CommutatorCoefficientMatrix cO (p, k, m) (i', j')) =
        if (i, j) = (i', j') then 1 else 0)
    {n : ℕ} {D : Matrix (Fin a) (Fin a) A.R} (hD : EntriesMemIdeal₂ (maximalIdeal A.R ^ n) D)
    (h0 : D ⟨0, ha⟩ ⟨0, ha⟩ = 0) :
    EntriesMemIdeal₂ (maximalIdeal A.R ^ (n + 1)) (LinearMatrixCombination w (fun p => D * (algebraMap (OE E) A.R).mapMatrix (cO p) -
      (algebraMap (OE E) A.R).mapMatrix (cO p) * D) - D) := by
  classical
  intro i j
  rw [Matrix.sub_apply, Wl_commutator_eq_sum]
  have hd : D i j = ∑ v : Fin a × Fin a,
      algebraMap (OE E) A.R (if (i, j) = v then 1 else 0) * D v.1 v.2 := by
    simp only [apply_ite (algebraMap (OE E) A.R), map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hd, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun v _ => ?_
  rw [← sub_mul, ← map_sub]
  by_cases hv : v = (⟨0, ha⟩, ⟨0, ha⟩)
  · subst hv; rw [h0, mul_zero]; exact zero_mem _
  · rw [pow_succ']
    refine Ideal.mul_mem_mul ((alg_mem A).2 (residue_eq_zero_iff_norm_lt_one₃.1 ?_)) (hD _ _)
    rw [map_sub, hw i j v.1 v.2 hv, apply_ite (rs E), map_one, map_zero, sub_self]

theorem conj_expand (I : Ideal R) {n : ℕ} (hn : 1 ≤ n) (u : GL (Fin a) R)
    (D T C : Matrix (Fin a) (Fin a) R) (hu : u.val = 1 + D) (hD : EntriesMemIdeal₂ (I ^ n) D) (hT : EntriesMemIdeal₂ I (T - C)) :
    EntriesMemIdeal₂ (I ^ (n + 1)) (u.val * T * u⁻¹.val - T - (D * C - C * D)) := by
  set V := u⁻¹.val
  have hV : V * (1 + D) = 1 := by rw [← hu]; exact u.inv_mul
  have e2 : V = 1 - D + V * D * D := by
    calc V = V * (1 + D) * (1 - D) + V * D * D := by noncomm_ring
      _ = 1 - D + V * D * D := by rw [hV, one_mul]
  have e3 : u.val * T * V - T - (D * C - C * D) =
      D * (T - C) - (T - C) * D - D * T * D + (1 + D) * T * (V * D * D) := by
    rw [hu]; nth_rewrite 1 [e2]; noncomm_ring
  have hT1 : EntriesMemIdeal₂ (I ^ 1) (T - C) := by rw [pow_one]; exact hT
  have hnn : I ^ (n + n) ≤ I ^ (n + 1) := Ideal.pow_le_pow_right (by omega)
  rw [e3]
  refine ((EntriesMemIdeal₂.mul hD hT1).sub ?_).sub ?_ |>.add ?_
  · rw [add_comm n 1]; exact EntriesMemIdeal₂.mul hT1 hD
  · exact (EntriesMemIdeal₂.mul (hD.mul_right T) hD).mono hnn
  · exact ((EntriesMemIdeal₂.mul (hD.mul_left V) hD).mul_left _).mono hnn

noncomputable def Phi (w : Fin a × Fin a → Fin a → Fin a → Fin a → Fin a → OE E)
    (cO : Fin a × Fin a → Matrix (Fin a) (Fin a) (OE E)) (gs : Fin a × Fin a → G) (τ : Rep a R) :
    Matrix (Fin a) (Fin a) R :=
  LinearMatrixCombination w (fun p => (τ (gs p)).val - (algebraMap (OE E) R).mapMatrix (cO p))

theorem step (A : CompleteNoetherianLocalAlgebra E) (ha : 0 < a) {w : Fin a × Fin a → Fin a → Fin a → Fin a → Fin a → OE E}
    {cO : Fin a × Fin a → Matrix (Fin a) (Fin a) (OE E)}
    (hw : ∀ i j i' j', (i', j') ≠ (⟨0, ha⟩, ⟨0, ha⟩) →
      rs E (∑ p, ∑ k, ∑ m, w p i j k m * CommutatorCoefficientMatrix cO (p, k, m) (i', j')) =
        if (i, j) = (i', j') then 1 else 0)
    (gs : Fin a × Fin a → G) {n : ℕ} (hn : 1 ≤ n) (τ : Rep a A.R)
    (hτ : ∀ p, EntriesMemIdeal₂ (maximalIdeal A.R) ((τ (gs p)).val - (algebraMap (OE E) A.R).mapMatrix (cO p)))
    (u : GL (Fin a) A.R) (D : Matrix (Fin a) (Fin a) A.R) (hu : u.val = 1 + D)
    (hD : EntriesMemIdeal₂ (maximalIdeal A.R ^ n) D) (h0 : D ⟨0, ha⟩ ⟨0, ha⟩ = 0) :
    EntriesMemIdeal₂ (maximalIdeal A.R ^ (n + 1)) (Phi w cO gs (cj u τ) - Phi w cO gs τ - D) := by
  set C := fun p => (algebraMap (OE E) A.R).mapMatrix (cO p)
  have e : Phi w cO gs (cj u τ) - Phi w cO gs τ - D = LinearMatrixCombination w (fun p =>
      (u.val * (τ (gs p)).val * u⁻¹.val - (τ (gs p)).val - (D * C p - C p * D)) +
        (D * C p - C p * D)) - D := by
    rw [Phi, Phi, ← Wl_map_sub]; congr 2; funext p; simp only [cj, Units.val_mul]; abel
  rw [e, Wl_map_add, add_sub_assoc]
  exact (MI_Wl_of_forall _ fun p => conj_expand _ hn u D _ _ hu hD (hτ p)).add (linearMatrixCombination_commutator_sub_mem A ha hw hD h0)

end PolarisedDeformation.df2
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.df1

namespace PolarisedDeformation.df2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}

theorem cong_inv {R : Type} [CommRing R] {I : Ideal R} {u v : GL (Fin a) R} (h : Cong I u v) :
    Cong I u⁻¹ v⁻¹ := by
  have e : u⁻¹.val - v⁻¹.val = u⁻¹.val * (v.val - u.val) * v⁻¹.val := by
    rw [mul_sub, sub_mul, Units.mul_inv_cancel_right, Units.inv_mul, one_mul]
  have hvu : EntriesMemIdeal₂ I (v.val - u.val) := fun i j => by
    rw [Matrix.sub_apply, ← neg_sub]; exact I.neg_mem (h i j)
  intro i j
  have := ((hvu.mul_left u⁻¹.val).mul_right v⁻¹.val) i j
  rw [← e, Matrix.sub_apply] at this
  exact this

theorem bar_one (A : CompleteNoetherianLocalAlgebra E) {β : GL (Fin a) A.R} (hβ : One A β) :
    (rr A).mapMatrix β.val = 1 ∧ (rr A).mapMatrix (β⁻¹).val = 1 := by
  have h1 : (rr A).mapMatrix β.val = 1 := by
    rw [← sub_eq_zero, ← map_one (rr A).mapMatrix, ← map_sub]; exact (MI_maximalIdeal_iff_mapMatrix_eq_zero A).1 hβ
  refine ⟨h1, ?_⟩
  have := congrArg (rr A).mapMatrix β.inv_mul
  rwa [map_mul, h1, mul_one, map_one] at this

theorem cj_sub_mem_maximalIdeal (A : CompleteNoetherianLocalAlgebra E) {β : GL (Fin a) A.R} (hβ : One A β) {σ : Rep a A.R} {g : G}
    {C : Matrix (Fin a) (Fin a) A.R} (h : EntriesMemIdeal₂ (maximalIdeal A.R) ((σ g).val - C)) :
    EntriesMemIdeal₂ (maximalIdeal A.R) ((cj β σ g).val - C) := by
  obtain ⟨h1, h2⟩ := bar_one A hβ
  rw [MI_maximalIdeal_iff_mapMatrix_eq_zero] at h ⊢
  simp only [cj, Units.val_mul, map_sub, map_mul, h1, h2, one_mul, mul_one] at h ⊢
  exact h

variable {w : Fin a × Fin a → Fin a → Fin a → Fin a → Fin a → OE E}
  {cO : Fin a × Fin a → Matrix (Fin a) (Fin a) (OE E)} {gs : Fin a × Fin a → G}

theorem phi_cong {A : CompleteNoetherianLocalAlgebra E} {σ : Rep a A.R} {I : Ideal A.R} {β β' : GL (Fin a) A.R}
    (h : Cong I β β') : EntriesMemIdeal₂ I (Phi w cO gs (cj β σ) - Phi w cO gs (cj β' σ)) := by
  rw [Phi, Phi, ← Wl_map_sub]
  refine MI_Wl_of_forall _ fun p i j => ?_
  have hc := ((h.mul (fun i j => by simp : Cong I (σ (gs p)) (σ (gs p)))).mul (cong_inv h)) i j
  simp only [cj, Matrix.sub_apply, sub_sub_sub_cancel_right]
  exact hc

theorem stepEx (A : CompleteNoetherianLocalAlgebra E) (ha : 0 < a)
    (hw : ∀ i j i' j', (i', j') ≠ (⟨0, ha⟩, ⟨0, ha⟩) →
      rs E (∑ p, ∑ k, ∑ m, w p i j k m * CommutatorCoefficientMatrix cO (p, k, m) (i', j')) =
        if (i, j) = (i', j') then 1 else 0)
    (hw0 : ∀ p k m, w p ⟨0, ha⟩ ⟨0, ha⟩ k m = 0) (σ : Rep a A.R)
    (hσ : ∀ p, EntriesMemIdeal₂ (maximalIdeal A.R) ((σ (gs p)).val - (algebraMap (OE E) A.R).mapMatrix (cO p)))
    (n : ℕ) (β : GL (Fin a) A.R) (hβ : One A β)
    (hΦ : EntriesMemIdeal₂ (maximalIdeal A.R ^ (n + 1)) (Phi w cO gs (cj β σ))) :
    ∃ β', One A β' ∧ EntriesMemIdeal₂ (maximalIdeal A.R ^ (n + 1 + 1)) (Phi w cO gs (cj β' σ)) ∧
      Cong (maximalIdeal A.R ^ (n + 1)) β β' := by
  set τ := cj β σ
  set D := -Phi w cO gs τ with hDdef
  have hD : EntriesMemIdeal₂ (maximalIdeal A.R ^ (n + 1)) D := hΦ.neg
  have h0 : D ⟨0, ha⟩ ⟨0, ha⟩ = 0 := by simp [D, Phi, LinearMatrixCombination, hw0]
  have hD1 : EntriesMemIdeal₂ (maximalIdeal A.R) D := hD.mono (Ideal.pow_le_self (by omega))
  have hr : (residue A.R).mapMatrix (1 + D) = 1 :=
    (mapOne _).1 (fun i j => by rw [add_sub_cancel_left]; exact hD1 i j)
  set u := mkU (1 + D) hr
  have hu : u.val = 1 + D := mkU_val _ _
  have hτ : ∀ p, EntriesMemIdeal₂ (maximalIdeal A.R) ((τ (gs p)).val - (algebraMap (OE E) A.R).mapMatrix (cO p)) :=
    fun p => cj_sub_mem_maximalIdeal A hβ (hσ p)
  have hs := step A ha hw gs (n := n + 1) (by omega) τ hτ u D hu hD h0
  have e1 : cj (u * β) σ = cj u τ := by funext g; simp only [τ, cj]; group
  refine ⟨u * β, ?_, ?_, ?_⟩
  · have e : (u * β).val - 1 = (β.val - 1) + D * β.val := by rw [Units.val_mul, hu]; noncomm_ring
    show EntriesMemIdeal₂ _ _
    rw [e]; exact (show EntriesMemIdeal₂ _ (β.val - 1) from hβ).add (hD1.mul_right _)
  · rw [e1]
    have e : Phi w cO gs (cj u τ) = Phi w cO gs (cj u τ) - Phi w cO gs τ - D := by
      rw [hDdef]; abel
    rw [e]; exact hs
  · intro i j
    have e : β.val - (u * β).val = -(D * β.val) := by rw [Units.val_mul, hu]; noncomm_ring
    rw [← Matrix.sub_apply, e]; exact (hD.mul_right β.val).neg i j

theorem norm_ex (A : CompleteNoetherianLocalAlgebra E) (ha : 0 < a)
    (hw : ∀ i j i' j', (i', j') ≠ (⟨0, ha⟩, ⟨0, ha⟩) →
      rs E (∑ p, ∑ k, ∑ m, w p i j k m * CommutatorCoefficientMatrix cO (p, k, m) (i', j')) =
        if (i, j) = (i', j') then 1 else 0)
    (hw0 : ∀ p k m, w p ⟨0, ha⟩ ⟨0, ha⟩ k m = 0) (σ : Rep a A.R)
    (hσ : ∀ p, EntriesMemIdeal₂ (maximalIdeal A.R) ((σ (gs p)).val - (algebraMap (OE E) A.R).mapMatrix (cO p))) :
    ∃ β, One A β ∧ Phi w cO gs (cj β σ) = 0 := by
  choose! nxt h1 h2 h3 using stepEx (gs := gs) A ha hw hw0 σ hσ
  let sq : ℕ → GL (Fin a) A.R := fun n => Nat.rec 1 (fun n b => nxt n b) n
  have inv : ∀ n, One A (sq n) ∧ EntriesMemIdeal₂ (maximalIdeal A.R ^ (n + 1)) (Phi w cO gs (cj (sq n) σ)) := by
    intro n
    induction n with
    | zero =>
      have e : cj (1 : GL (Fin a) A.R) σ = σ := by funext g; simp [cj]
      show One A 1 ∧ EntriesMemIdeal₂ (maximalIdeal A.R ^ (0 + 1)) (Phi w cO gs (cj 1 σ))
      rw [e, zero_add, pow_one]
      exact ⟨fun i j => by simp, MI_Wl_of_forall _ hσ⟩
    | succ n ih => exact ⟨h1 n _ ih.1 ih.2, h2 n _ ih.1 ih.2⟩
  obtain ⟨β, hβ⟩ := GL_lim A sq fun n => h3 n _ (inv n).1 (inv n).2
  refine ⟨β, fun i j => by simpa [sq] using hβ 0 i j, EntriesMemIdeal₂.eq_zero A fun n => ?_⟩
  have := (phi_cong (w := w) (cO := cO) (gs := gs) (σ := σ) (hβ n)).add (inv n).2
  rw [sub_add_cancel] at this
  exact this.mono (Ideal.pow_le_pow_right (Nat.le_succ n))

theorem norm_uniq (A : CompleteNoetherianLocalAlgebra E) (ha : 0 < a)
    (hw : ∀ i j i' j', (i', j') ≠ (⟨0, ha⟩, ⟨0, ha⟩) →
      rs E (∑ p, ∑ k, ∑ m, w p i j k m * CommutatorCoefficientMatrix cO (p, k, m) (i', j')) =
        if (i, j) = (i', j') then 1 else 0) (τ : Rep a A.R)
    (hτ : ∀ p, EntriesMemIdeal₂ (maximalIdeal A.R) ((τ (gs p)).val - (algebraMap (OE E) A.R).mapMatrix (cO p)))
    (hΦ : Phi w cO gs τ = 0) (Y : GL (Fin a) A.R) (hY : One A Y) (hΦ' : Phi w cO gs (cj Y τ) = 0) :
    ∃ c : A.R, Y.val = Matrix.scalar (Fin a) c := by
  set y := Y.val ⟨0, ha⟩ ⟨0, ha⟩
  have hy1 : y - 1 ∈ maximalIdeal A.R := by
    have := hY ⟨0, ha⟩ ⟨0, ha⟩; rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this
  have hyu : IsUnit y := notMem_maximalIdeal.1 fun h => (maximalIdeal.isMaximal A.R).ne_top
    ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem h hy1))
  set z : A.R := ↑hyu.unit⁻¹
  have hz : z * y = 1 := hyu.val_inv_mul
  have hz1 : z - 1 ∈ maximalIdeal A.R := by
    have : z - 1 = -(z * (y - 1)) := by rw [mul_sub, hz]; ring
    rw [this]; exact neg_mem (Ideal.mul_mem_left _ _ hy1)
  have hS : (residue A.R).mapMatrix (Matrix.scalar (Fin a) z) = 1 := (mapOne _).1 fun i j => by
    by_cases h : i = j
    · subst h; simpa using hz1
    · simp [Matrix.one_apply, h]
  set S := mkU _ hS
  have hSv : S.val = Matrix.scalar (Fin a) z := mkU_val _ _
  have hc : ∀ x : GL (Fin a) A.R, S * x = x * S := fun x => Units.ext (by
    rw [Units.val_mul, Units.val_mul, hSv]
    exact (Matrix.scalar_commute z (fun _ => Commute.all _ _) _).eq)
  have hcj : cj (S * Y) τ = cj Y τ := by
    funext g; simp only [cj, mul_inv_rev]
    calc S * Y * τ g * (Y⁻¹ * S⁻¹) = S * (Y * τ g * Y⁻¹) * S⁻¹ := by group
      _ = (Y * τ g * Y⁻¹) * S * S⁻¹ := by rw [hc]
      _ = Y * τ g * Y⁻¹ := by group
  have hS1 : EntriesMemIdeal₂ (maximalIdeal A.R) (S.val - 1) := fun i j => by
    have := (mapOne S.val).2 (by rw [hSv]; exact hS) i j; exact this
  have key : ∀ n, EntriesMemIdeal₂ (maximalIdeal A.R ^ (n + 1)) ((S * Y).val - 1) := by
    intro n
    induction n with
    | zero =>
      have e : (S * Y).val - 1 = (S.val - 1) * Y.val + (Y.val - 1) := by
        rw [Units.val_mul]; noncomm_ring
      rw [zero_add, pow_one, e]; exact (hS1.mul_right _).add hY
    | succ n ih =>
      have h0 : ((S * Y).val - 1) ⟨0, ha⟩ ⟨0, ha⟩ = 0 := by
        rw [Units.val_mul, hSv, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_mul,
          Matrix.one_apply_eq, hz, sub_self]
      have hs := step A ha hw gs (n := n + 1) (by omega) τ hτ (S * Y) _ (by abel) ih h0
      rw [hcj, hΦ, hΦ', sub_zero, zero_sub] at hs
      simpa using hs.neg
  have h1 : (S * Y).val = 1 := sub_eq_zero.1 (EntriesMemIdeal₂.eq_zero A fun n =>
    (key n).mono (Ideal.pow_le_pow_right (Nat.le_succ n)))
  refine ⟨y, ?_⟩
  have e : Matrix.scalar (Fin a) y * (S * Y).val = Y.val := by
    rw [Units.val_mul, hSv, ← Matrix.mul_assoc, ← map_mul, mul_comm, hz, map_one, Matrix.one_mul]
  rw [← e, h1, Matrix.mul_one]

end PolarisedDeformation.df2
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.df1

namespace PolarisedDeformation.df2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}

theorem comm_all {K : Type} [Field K] (B : Fin a × Fin a → Matrix (Fin a) (Fin a) K)
    (hB : IsUnit (Matrix.of fun (p q : Fin a × Fin a) => B q p.1 p.2)) (D : Matrix (Fin a) (Fin a) K)
    (hD : ∀ q, D * B q = B q * D) (X : Matrix (Fin a) (Fin a) K) : D * X = X * D := by
  set M : Matrix (Fin a × Fin a) (Fin a × Fin a) K := Matrix.of fun p q => B q p.1 p.2
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 hB
  set c := M⁻¹ *ᵥ (fun p => X p.1 p.2)
  have hX : X = ∑ q, c q • B q := by
    have h1 : M *ᵥ c = fun p => X p.1 p.2 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    ext i j
    have := congrFun h1 (i, j)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at this
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← this]; exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [hX, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by rw [Matrix.mul_smul, Matrix.smul_mul, hD q]

theorem inj_of_basis {K : Type} [Field K] (ha : 0 < a) (B : Fin a × Fin a → Matrix (Fin a) (Fin a) K)
    (hB : IsUnit (Matrix.of fun (p q : Fin a × Fin a) => B q p.1 p.2)) (D : Matrix (Fin a) (Fin a) K)
    (hD : ∀ q, D * B q = B q * D) (h0 : D ⟨0, ha⟩ ⟨0, ha⟩ = 0) : D = 0 := by
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 fun i j =>
    (comm_all B hB D hD _).symm
  have : c = 0 := by rw [← h0, ← hc]; simp
  rw [← hc, this, map_zero]

variable {w : Fin a × Fin a → Fin a → Fin a → Fin a → Fin a → OE E}
  {cO : Fin a × Fin a → Matrix (Fin a) (Fin a) (OE E)} {gs : Fin a × Fin a → G}

theorem phi_map {R A : Type} [CommRing R] [CommRing A] [Algebra (OE E) R] [Algebra (OE E) A]
    (f : R →ₐ[OE E] A) (ρ : Rep a R) (i j : Fin a) :
    f (Phi w cO gs ρ i j) = Phi w cO gs (push (f : R →+* A) ρ) i j := by
  simp only [Phi, LinearMatrixCombination, map_sum, map_mul, AlgHom.commutes, Matrix.sub_apply, map_sub, pv,
    RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.coe_coe]

theorem phi_congr {R : Type} [CommRing R] [Algebra (OE E) R] {ρ ρ' : Rep a R}
    (h : ∀ p, ρ (gs p) = ρ' (gs p)) : Phi w cO gs ρ = Phi w cO gs ρ' := by
  simp only [Phi, h]

end PolarisedDeformation.df2
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.df1

namespace PolarisedDeformation.df2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}

theorem univEx' (hW : D.TWb) {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q N : ℕ}
    (Q : TaylorWilesData₂ E q) (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) : ∃ R r, IsUnivG F L T ρb Q R r := by
  obtain ⟨R₀, ρ₀, hGL, hU⟩ := framed hW Q hR hQ
  have ha : 0 < a := hR.odd.pos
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
  · rw [push_push, ← hf₀ g hg]; rfl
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
    rw [AlgHom.comp_toRingHom, ← push_push, hf' g hg, e2]
  exact Ideal.Quotient.algHom_ext _ (h3.trans (Ideal.Quotient.liftₐ_comp J f₀ hk).symm)

end PolarisedDeformation.df2
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.df1

namespace PolarisedDeformation.df2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}

theorem exConst (R : CompleteNoetherianLocalAlgebra E) (B : Type) [CommRing B] [Algebra (OE E) B]
    (hB : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap (OE E) B o = 0) :
    ∃ f : R.R →ₐ[OE E] B, ∀ x ∈ maximalIdeal R.R, f x = 0 := by
  let φ : OE E →+* R.R ⧸ maximalIdeal R.R := (Ideal.Quotient.mk _).comp (algebraMap (OE E) R.R)
  have hφ : Function.Surjective φ := by
    intro y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨o, ho⟩ := R.res x
    exact ⟨o, (Ideal.Quotient.eq.2 ho).symm⟩
  let e := RingHom.quotientKerEquivOfSurjective hφ
  have hk : ∀ o ∈ RingHom.ker φ, algebraMap (OE E) B o = 0 := fun o ho =>
    hB o ((alg_mem R).1 (Ideal.Quotient.eq_zero_iff_mem.1 ho))
  let g : R.R →+* B := (Ideal.Quotient.lift _ (algebraMap (OE E) B) hk).comp
    (e.symm.toRingHom.comp (Ideal.Quotient.mk _))
  have hg : ∀ o, g (algebraMap (OE E) R.R o) = algebraMap (OE E) B o := fun o => by
    have h1 : e (Ideal.Quotient.mk _ o) = φ o := RingHom.quotientKerEquivOfSurjective_apply_mk hφ o
    have h2 : e.symm (φ o) = Ideal.Quotient.mk _ o := by rw [← h1, RingEquiv.symm_apply_apply]
    show Ideal.Quotient.lift _ (algebraMap (OE E) B) hk (e.symm (φ o)) = _
    rw [h2, Ideal.Quotient.lift_mk]
  refine ⟨{ g with commutes' := hg }, fun x hx => ?_⟩
  show g x = 0
  simp only [g, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]

theorem maximalIdeal_le_span_trace_sup_sq (hW : D.TWb) {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q N : ℕ}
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
  obtain ⟨-, -, h3⟩ := D.schur l a E (Gal L) ρb B (push (fc : R.R →+* B.R) r) hR.fd hR.odd.pos hirr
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

end PolarisedDeformation.df2
end
